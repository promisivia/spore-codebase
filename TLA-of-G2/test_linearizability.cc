#include "help_update.h"
#include <iostream>
#include <thread>
#include <vector>
#include <chrono>
#include <cassert>
#include <atomic>
#include <random>
#include <mutex>
#include <map>
#include <algorithm>
#include <iomanip>

// Operation type
enum class OpType {
  UPDATE,
  LOAD
};

// Operation record
struct Operation {
  OpType type;
  size_t thread_id;
  uintptr_t value;  // For UPDATE: the value written; for LOAD: the value read
  uint64_t start_time;  // Start time (nanoseconds)
  uint64_t end_time;    // End time (nanoseconds)
  bool success;         // Whether the operation succeeded (for UPDATE)
  
  Operation(OpType t, size_t tid, uintptr_t v, uint64_t start, uint64_t end, bool s = true)
    : type(t), thread_id(tid), value(v), start_time(start), end_time(end), success(s) {}
};

// Global operation history (thread-safe)
std::mutex history_mutex;
std::vector<Operation> operation_history;

// Get current time (nanoseconds)
uint64_t get_time_ns() {
  return std::chrono::duration_cast<std::chrono::nanoseconds>(
    std::chrono::high_resolution_clock::now().time_since_epoch()
  ).count();
}

// Update thread
void updater_thread(HelpUpdateMechanism* mechanism, size_t thread_id, 
                    int num_updates, std::atomic<bool>& stop_flag) {
  std::random_device rd;
  std::mt19937 gen(rd());
  std::uniform_int_distribution<> dis(1, 1000);
  
  for (int i = 0; i < num_updates && !stop_flag.load(); ++i) {
    // Generate a unique pointer value (ensure 8-byte alignment)
    uintptr_t new_val = (thread_id * 1000000ULL + i) * 8;
    
    uint64_t start = get_time_ns();
    bool success = false;
    
    // Loop until cas_ptr succeeds
    while (!success && !stop_flag.load()) {
      // Read current global_ptr value (clear lock bit) as old_val
      uintptr_t cur_global = mechanism->global_ptr.load();
      uintptr_t old_val = clear_lock_bit(cur_global);
      
      // If there's a lock bit, help update first
      if (has_lock_bit(cur_global)) {
        old_val = mechanism->help_update(old_val, 0);
        // Re-read global_ptr
        cur_global = mechanism->global_ptr.load();
        old_val = clear_lock_bit(cur_global);
      }
      
      // Try cas_ptr
      success = mechanism->cas_ptr(old_val, new_val);
      
      if (success) {
        // cas_ptr succeeded, record to history
        uint64_t end = get_time_ns();
        {
          std::lock_guard<std::mutex> lock(history_mutex);
          operation_history.emplace_back(OpType::UPDATE, thread_id, new_val, start, end, true);
        }
      } else {
        // cas_ptr failed, re-read global_ptr value and retry
        // No need to record failed operations, just retry
      }
    }
    
    // Random sleep to simulate actual workload
    std::this_thread::sleep_for(std::chrono::microseconds(dis(gen)));
  }
}

// Load thread
void loader_thread(HelpUpdateMechanism* mechanism, size_t thread_id,
                   std::atomic<bool>& stop_flag) {
  std::random_device rd;
  std::mt19937 gen(rd());
  std::uniform_int_distribution<> dis(1, 100);
  
  while (!stop_flag.load()) {
    uint64_t start = get_time_ns();
    uintptr_t value = mechanism->load_ptr(thread_id);
    uint64_t end = get_time_ns();
    
    {
      std::lock_guard<std::mutex> lock(history_mutex);
      operation_history.emplace_back(OpType::LOAD, thread_id, value, start, end, true);
    }
    
    // Random sleep
    std::this_thread::sleep_for(std::chrono::microseconds(dis(gen)));
  }
}

// Verify linearizability: check if there exists a valid operation sequence
bool verify_linearizability(const std::vector<Operation>& history) {
  // Create an operation sequence sorted by linearization points
  // Linearization point: for UPDATE it's the time when global_ptr is successfully set,
  //                      for LOAD it's the time when replica is read
  // We use the operation's end time as an approximation of the linearization point
  
  if (history.empty()) {
    return true;
  }
  
  // Find the earliest time as baseline
  uint64_t base_time = history[0].start_time;
  for (const auto& op : history) {
    base_time = std::min(base_time, op.start_time);
  }
  
  std::vector<Operation> sorted_ops = history;
  
  // Sort by end time (linearization point)
  std::sort(sorted_ops.begin(), sorted_ops.end(), 
    [](const Operation& a, const Operation& b) {
      if (a.end_time != b.end_time) {
        return a.end_time < b.end_time;
      }
      // If times are equal, UPDATE takes precedence over LOAD (more conservative)
      if (a.type != b.type) {
        return a.type == OpType::UPDATE;
      }
      return a.thread_id < b.thread_id;
    });
  
  // Verify linearizability: only UPDATE completing before LOAD starts and LOAD not seeing it is wrong
  // Rules:
  // 1. If UPDATE completes before LOAD starts, LOAD must see UPDATE's value (or a later value)
  // 2. If UPDATE and LOAD overlap, LOAD may see old or new value, both are valid
  // 3. If LOAD completes before UPDATE starts, LOAD seeing old value is valid
  
  size_t violation_count = 0;
  
  for (size_t i = 0; i < sorted_ops.size(); ++i) {
    const auto& op = sorted_ops[i];
    
    if (op.type == OpType::LOAD) {
      // For each LOAD, check all UPDATEs that completed before it started
      uintptr_t actual = clear_lock_bit(op.value);
      
      // Find the last UPDATE that completed before LOAD started
      uintptr_t last_update_before_load = 0;
      bool found_update_before_load = false;
      
      for (size_t j = 0; j < sorted_ops.size(); ++j) {
        if (sorted_ops[j].type == OpType::UPDATE) {
          // UPDATE completed before LOAD started
          if (sorted_ops[j].end_time <= op.start_time) {
            last_update_before_load = clear_lock_bit(sorted_ops[j].value);
            found_update_before_load = true;
          } else {
            // Encountered first UPDATE that overlaps with LOAD, stop searching
            break;
          }
        }
      }
      
      // If found UPDATE that completed before LOAD started, LOAD must see this value or a later value
      if (found_update_before_load) {
        // Check if actual equals any UPDATE value that completed before LOAD started
        // or equals a later UPDATE value (even if overlapping with LOAD)
        bool sees_valid_value = false;
        
        // Iterate through all UPDATEs, check if actual equals some UPDATE value
        for (size_t k = 0; k < sorted_ops.size(); ++k) {
          if (sorted_ops[k].type == OpType::UPDATE) {
            uintptr_t update_value = clear_lock_bit(sorted_ops[k].value);
            if (actual == update_value) {
              // If this UPDATE completed before LOAD started, or overlaps with LOAD, both are valid
              // Overlap condition: UPDATE start time < LOAD end time AND UPDATE end time > LOAD start time
              // Or: UPDATE completed before LOAD started
              bool update_before_load = (sorted_ops[k].end_time <= op.start_time);
              bool update_overlaps_load = (sorted_ops[k].start_time < op.end_time) && 
                                         (sorted_ops[k].end_time > op.start_time);
              if (update_before_load || update_overlaps_load) {
                sees_valid_value = true;
                break;
              }
            }
          }
        }
        
        // If actual doesn't equal any UPDATE value, check if it's the initial value 0
        // Initial value 0 is only valid if no UPDATE has completed
        if (!sees_valid_value && actual == 0) {
          // Check if any UPDATE completed before LOAD started
          // If yes, actual=0 is invalid
          sees_valid_value = !found_update_before_load;
        }
        
        if (!sees_valid_value) {
          if (violation_count < 10) {  // Only print first 10 violations
            std::cerr << "Linearizability violation #" << (violation_count + 1) << "!" << std::endl;
            std::cerr << "  Thread " << op.thread_id << " LOAD started at " 
                      << (op.start_time - base_time) / 1000.0 << " us"
                      << ", ended at " << (op.end_time - base_time) / 1000.0 << " us" << std::endl;
            std::cerr << "  Returned: " << std::hex << actual << std::dec << std::endl;
            
            // Find the UPDATE operation corresponding to last_update_before_load, print its start and end time
            for (size_t j = 0; j < sorted_ops.size(); ++j) {
              if (sorted_ops[j].type == OpType::UPDATE) {
                uintptr_t update_value = clear_lock_bit(sorted_ops[j].value);
                if (update_value == last_update_before_load && 
                    sorted_ops[j].end_time <= op.start_time) {
                  std::cerr << "  Last UPDATE before load: value=" << std::hex << last_update_before_load << std::dec
                            << ", started at " << (sorted_ops[j].start_time - base_time) / 1000.0 << " us"
                            << ", ended at " << (sorted_ops[j].end_time - base_time) / 1000.0 << " us" << std::endl;
                  break;
                }
              }
            }
            
            // Print all possibly overlapping UPDATE operations
            // Overlap condition: UPDATE start time < LOAD end time AND UPDATE end time > LOAD start time
            std::cerr << "  Overlapping UPDATEs:" << std::endl;
            size_t overlapping_count = 0;
            for (size_t j = 0; j < sorted_ops.size(); ++j) {
              if (sorted_ops[j].type == OpType::UPDATE) {
                // Check if overlapping: UPDATE and LOAD time overlap
                bool overlaps = (sorted_ops[j].start_time < op.end_time) && 
                                (sorted_ops[j].end_time > op.start_time);
                if (overlaps) {
                  uintptr_t update_value = clear_lock_bit(sorted_ops[j].value);
                  std::cerr << "    UPDATE #" << overlapping_count + 1 
                            << ": value=" << std::hex << update_value << std::dec
                            << ", thread=" << sorted_ops[j].thread_id
                            << ", started at " << (sorted_ops[j].start_time - base_time) / 1000.0 << " us"
                            << ", ended at " << (sorted_ops[j].end_time - base_time) / 1000.0 << " us" << std::endl;
                  overlapping_count++;
                }
              }
            }
            if (overlapping_count == 0) {
              std::cerr << "    (none)" << std::endl;
            }
          }
          violation_count++;
        }
      }
    }
  }
  
  if (violation_count > 0) {
    std::cerr << "Total violations: " << violation_count << std::endl;
    return false;
  }
  
  return true;
}

int main() {
  const size_t num_threads = 8;
  const int num_updates_per_thread = 100;
  const int test_duration_seconds = 5;
  
  std::cout << "=== Linearizability Test ===" << std::endl;
  std::cout << "Threads: " << num_threads << std::endl;
  std::cout << "Updates per updater: " << num_updates_per_thread << std::endl;
  std::cout << "Test duration: " << test_duration_seconds << " seconds" << std::endl;
  std::cout << std::endl;
  
  HelpUpdateMechanism mechanism(num_threads);
  std::atomic<bool> stop_flag(false);
  std::vector<std::thread> threads;
  
  // Start update threads (first half)
  size_t num_updaters = num_threads / 2;
  for (size_t i = 0; i < num_updaters; ++i) {
    threads.emplace_back(updater_thread, &mechanism, i, num_updates_per_thread, 
                        std::ref(stop_flag));
  }
  
  // Start load threads (second half)
  for (size_t i = num_updaters; i < num_threads; ++i) {
    threads.emplace_back(loader_thread, &mechanism, i, std::ref(stop_flag));
  }
  
  // Run test
  std::this_thread::sleep_for(std::chrono::seconds(test_duration_seconds));
  stop_flag.store(true);
  
  // Wait for all threads to complete
  for (auto& t : threads) {
    t.join();
  }
  
  std::cout << "Total operations recorded: " << operation_history.size() << std::endl;
  
  // Count operation types
  size_t num_updates = 0;
  size_t num_loads = 0;
  for (const auto& op : operation_history) {
    if (op.type == OpType::UPDATE) {
      num_updates++;
    } else {
      num_loads++;
    }
  }
  std::cout << "  Updates: " << num_updates << std::endl;
  std::cout << "  Loads: " << num_loads << std::endl;
  std::cout << std::endl;
  
  // Verify linearizability
  std::cout << "Verifying linearizability..." << std::endl;
  bool passed = verify_linearizability(operation_history);
  
  if (passed) {
    std::cout << "✓ Linearizability test PASSED!" << std::endl;
    
    // Print some statistics
    if (!operation_history.empty()) {
      uint64_t min_time = operation_history[0].start_time;
      uint64_t max_time = operation_history[0].end_time;
      for (const auto& op : operation_history) {
        min_time = std::min(min_time, op.start_time);
        max_time = std::max(max_time, op.end_time);
      }
      double duration_seconds = (max_time - min_time) / 1e9;
      std::cout << "Test duration: " << std::fixed << std::setprecision(2) 
                << duration_seconds << " seconds" << std::endl;
      std::cout << "Operations per second: " 
                << std::fixed << std::setprecision(0)
                << (operation_history.size() / duration_seconds) << std::endl;
    }
    
    return 0;
  } else {
    std::cerr << "✗ Linearizability test FAILED!" << std::endl;
    if (!passed) {
      std::cerr << "  Linearizability check failed" << std::endl;
    }
    return 1;
  }
}

