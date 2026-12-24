// Not lookalikes (see unsafe_cell.rs): these paths start with neither `std::` nor `core::`. `extern crate alloc as std_alloc` and
// `extern crate core as real_core` name the compiler's own crates.

#![allow(dead_code)]

extern crate alloc as std_alloc;
extern crate core as real_core;

mod core_ext { pub fn f() -> u8 { 1 } }

mod outer {
    pub mod core { pub fn g() -> u8 { 2 } } // outer::core::g
}

mod cell { pub struct UnsafeCell<T> { pub v: T } }

unsafe fn real(p: *mut std::cell::UnsafeCell<u8>, q: *mut cell::UnsafeCell<u8>)
//@ req true;
//@ ens true;
{
}

fn main() {}
