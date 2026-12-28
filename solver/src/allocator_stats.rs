use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

struct CountingAllocator;

static TRACKING: AtomicBool = AtomicBool::new(false);
static ALLOCATION_EVENTS: AtomicU64 = AtomicU64::new(0);
static REALLOCATION_EVENTS: AtomicU64 = AtomicU64::new(0);
static DEALLOCATION_EVENTS: AtomicU64 = AtomicU64::new(0);
static ALLOCATED_BYTES: AtomicU64 = AtomicU64::new(0);
static DEALLOCATED_BYTES: AtomicU64 = AtomicU64::new(0);

#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;

unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let pointer = unsafe { System.alloc(layout) };
        if !pointer.is_null() && TRACKING.load(Ordering::Relaxed) {
            ALLOCATION_EVENTS.fetch_add(1, Ordering::Relaxed);
            ALLOCATED_BYTES.fetch_add(layout.size() as u64, Ordering::Relaxed);
        }
        pointer
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        if TRACKING.load(Ordering::Relaxed) {
            DEALLOCATION_EVENTS.fetch_add(1, Ordering::Relaxed);
            DEALLOCATED_BYTES.fetch_add(layout.size() as u64, Ordering::Relaxed);
        }
        unsafe { System.dealloc(pointer, layout) };
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let new_pointer = unsafe { System.realloc(pointer, layout, new_size) };
        if !new_pointer.is_null() && TRACKING.load(Ordering::Relaxed) {
            REALLOCATION_EVENTS.fetch_add(1, Ordering::Relaxed);
            ALLOCATED_BYTES.fetch_add(new_size as u64, Ordering::Relaxed);
            DEALLOCATED_BYTES.fetch_add(layout.size() as u64, Ordering::Relaxed);
        }
        new_pointer
    }
}

#[derive(Clone, Copy, Debug)]
pub struct AllocationSnapshot {
    pub allocation_events: u64,
    pub reallocation_events: u64,
    pub deallocation_events: u64,
    pub allocated_bytes_requested: u64,
    pub deallocated_bytes: u64,
}

pub fn start_tracking() {
    TRACKING.store(false, Ordering::SeqCst);
    ALLOCATION_EVENTS.store(0, Ordering::Relaxed);
    REALLOCATION_EVENTS.store(0, Ordering::Relaxed);
    DEALLOCATION_EVENTS.store(0, Ordering::Relaxed);
    ALLOCATED_BYTES.store(0, Ordering::Relaxed);
    DEALLOCATED_BYTES.store(0, Ordering::Relaxed);
    TRACKING.store(true, Ordering::SeqCst);
}

pub fn stop_tracking() -> AllocationSnapshot {
    TRACKING.store(false, Ordering::SeqCst);
    AllocationSnapshot {
        allocation_events: ALLOCATION_EVENTS.load(Ordering::Relaxed),
        reallocation_events: REALLOCATION_EVENTS.load(Ordering::Relaxed),
        deallocation_events: DEALLOCATION_EVENTS.load(Ordering::Relaxed),
        allocated_bytes_requested: ALLOCATED_BYTES.load(Ordering::Relaxed),
        deallocated_bytes: DEALLOCATED_BYTES.load(Ordering::Relaxed),
    }
}
