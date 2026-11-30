#![feature(core_intrinsics)]
#![allow(internal_features)]
use std::intrinsics::{self, AtomicOrdering as AO};
pub unsafe fn load(p: *const u8) -> u8 { unsafe { intrinsics::atomic_load::<u8, {AO::Relaxed}, false>(p) } }
fn main() {}
