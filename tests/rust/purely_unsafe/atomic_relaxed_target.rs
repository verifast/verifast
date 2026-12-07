// A non-volatile Relaxed atomic load works on read-only memory only up to a
// size limit that depends on rustc's target_arch (see "Atomic accesses to
// read-only memory" in the core::sync::atomic docs): 4 bytes on targets such
// as x86, 8 bytes on targets such as x86_64, aarch64 and riscv64, and no
// guarantee on other targets, such as arm64ec. The LLVM triple is not used:
// Apple's aarch64 triples begin with arm64, like Windows ARM64EC's.
//
// Each function loads through a read-only share (any byte fraction). It must
// verify exactly when its operand fits the target's limit; otherwise VeriFast
// requires byte permission 1. check_atomic_relaxed_targets.py verifies one
// function at a time (the header plus the block after one "// case:" line) for
// several targets. It needs those targets' standard libraries, so this file is
// not in testsuite.mysh.
#![feature(core_intrinsics)]
#![allow(internal_features)]
use std::intrinsics::{self, AtomicOrdering as AO};

// case: u32
unsafe fn load_u32(p: *mut u32) -> u32
//@ req [?f]std::intrinsics::atomic_points_to(p, ?perm, ?inv_);
//@ ens [f]std::intrinsics::atomic_points_to(p, perm, inv_) &*& inv_(result) == true;
{
    unsafe { intrinsics::atomic_load::<u32, { AO::Relaxed }, false>(p) }
}

// case: u64
unsafe fn load_u64(p: *mut u64) -> u64
//@ req [?f]std::intrinsics::atomic_points_to(p, ?perm, ?inv_);
//@ ens [f]std::intrinsics::atomic_points_to(p, perm, inv_) &*& inv_(result) == true;
{
    unsafe { intrinsics::atomic_load::<u64, { AO::Relaxed }, false>(p) }
}

// case: usize
unsafe fn load_usize(p: *mut usize) -> usize
//@ req [?f]std::intrinsics::atomic_points_to(p, ?perm, ?inv_);
//@ ens [f]std::intrinsics::atomic_points_to(p, perm, inv_) &*& inv_(result) == true;
{
    unsafe { intrinsics::atomic_load::<usize, { AO::Relaxed }, false>(p) }
}

// case: ptr
unsafe fn load_ptr(p: *mut *mut u8) -> *mut u8
//@ req [?f]std::intrinsics::atomic_points_to(p, ?perm, ?inv_);
//@ ens [f]std::intrinsics::atomic_points_to(p, perm, inv_) &*& inv_(result) == true;
{
    unsafe { intrinsics::atomic_load::<*mut u8, { AO::Relaxed }, false>(p) }
}

// end of cases

fn main() {}
