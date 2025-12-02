#ifndef HELP_UPDATE_H
#define HELP_UPDATE_H

#include <atomic>
#include <cstdint>
#include <cstddef>
#include <vector>
#include <thread>
#include <cassert>

#define cas(old_val, new_val) compare_exchange_weak(old_val, new_val)

static inline bool current_cas(std::atomic<uintptr_t> &ptr, uintptr_t old_val, uintptr_t new_val) {
  if (ptr.cas(old_val, new_val)) {
    return true;
  } else {
    if (ptr.load() == new_val) {
      return true;
    } else {
      return false;
    }
  }
}

// Assume pointers are 8-byte aligned, so the last bit is always 0
// Use the last bit as lock bit: 1 indicates ongoing replica update

// Clear lock bit (set last bit to 0)
inline uintptr_t clear_lock_bit(uintptr_t ptr) {
  return ptr & ~static_cast<uintptr_t>(1);
}

// Set lock bit (set last bit to 1)
inline uintptr_t set_lock_bit(uintptr_t ptr) {
  return ptr | static_cast<uintptr_t>(1);
}

// Check if lock bit is set
inline bool has_lock_bit(uintptr_t ptr) {
  return (ptr & static_cast<uintptr_t>(1)) != 0;
}

// Help update mechanism class
class HelpUpdateMechanism {
public:
  // Global pointer (use last bit as lock bit)
  std::atomic<uintptr_t> global_ptr;
  
  // Replica pointer array for each thread
  std::vector<std::atomic<uintptr_t>> replica_ptrs;
  
  // Number of threads
  size_t num_threads;
  
  HelpUpdateMechanism(size_t num_threads) 
    : global_ptr(0), replica_ptrs(num_threads), num_threads(num_threads) {
    // Initialize all replicas to 0
    for (size_t i = 0; i < num_threads; ++i) {
      replica_ptrs[i].store(0, std::memory_order_relaxed);
    }
  }

  // Update all replicas for one round
  // @expected_val: expected value
  // @start_check_id: thread id to start checking from
  // @return: if returns, this round of update succeeded; true means expected_val didn't change, false means expected_val changed
  bool help_update(uint64_t expected_val, uint64_t start_check_id) {
    // Starting from thread start_check_id, help update sequentially
    for (size_t i = start_check_id; i < num_threads; ++i) {
      // (1) Check if global_ptr has no lock bit and hasn't been modified, if so return
      uintptr_t cur_global_ptr = global_ptr.load();
      if (clear_lock_bit(cur_global_ptr) == expected_val && !has_lock_bit(cur_global_ptr)) {
        return true;
      }
      // (2) Try to update each replica sequentially
      uintptr_t local_r = replica_ptrs[i].load();
      if (clear_lock_bit(local_r) != expected_val) {
        // Need to help update
        // (2.1) First check if this replica was modified because global changed
        cur_global_ptr = global_ptr.load();
        if (clear_lock_bit(cur_global_ptr) != expected_val) {
          // Return failure immediately
          return false;
        }
        // (2.2) Not because global changed, meaning this replica is older, need to help update
        if (!current_cas(replica_ptrs[i], local_r, set_lock_bit(expected_val))) {
          // Help failed, return current replica value
          return false;
        }
      }
    }

    // First one to successfully help everyone update, modify global global_ptr to expected_val.0
    if (current_cas(global_ptr, set_lock_bit(expected_val), expected_val)) {
      // !!! COMMIT POINT of writer !!!
      return true;
    } else {
      // CAS failed, global_ptr was updated by someone else, restart
      return false;
    }
  }
  
  // Update global pointer
  // Algorithm: write G as A.1, then write each R[i] as A.1 sequentially, after all done write G as A.0
  bool cas_ptr(uintptr_t old_val, uintptr_t new_val) {
    uintptr_t cur_global = global_ptr.load();
    
    // (0) If there's a lock bit currently, help update first (wait for other updates to complete)
    if (has_lock_bit(cur_global)) {
      help_update(clear_lock_bit(cur_global), 0);
    }

    // (1) CAS global pointer to new_val.1
    if (!global_ptr.cas(old_val, set_lock_bit(new_val))) {
      // CAS failed, return false directly for outer logic to handle
      return false;
    }
    // (2) CAS succeeded (commit point)
    // (2.1) Write each R[i] as A.1 sequentially
    help_update(new_val, 0);
    // CAS failed, and not because someone cleared global_ptr early; means global_ptr was modified
    // But only possible because this round's global was successfully updated but then changed again, still can return true
    return true;
  }
  
  // Load pointer (replica pointer for thread thread_id)
  // Algorithm:
  // (1) If R[i] ends with .0, continue directly
  // (2) If R[i] ends with .1, help update R[i+1] to R[N] as A.1
  // Return correct ptr (clear lock bit)
  uintptr_t load_ptr(size_t thread_id) {
    // Read own replica
    uintptr_t local_r = replica_ptrs[thread_id].load();
      
    // Case (1): If R[i] ends with .0, current R[i] is not updating G, can start from R[i] directly
    if (!has_lock_bit(local_r)) {
      // !!! COMMIT POINT of reader !!!
      return local_r;
    } else {
      // Case (2): If R[i] ends with .1, help update until all replicas and global have the same value
      help_update(clear_lock_bit(local_r), thread_id + 1);
      // !!! COMMIT POINT of reader !!!
      replica_ptrs[thread_id].cas(local_r, clear_lock_bit(local_r));
      return clear_lock_bit(local_r);
    }
  }
};

#endif // HELP_UPDATE_H
