// Accepted (with -skip_specless_fns): foreign fns of this crate, at the root and in modules (as `alloc::__rust_alloc` and
// `ffi::c_str::CString::from_raw::strlen`), called by their own names in bodies that VeriFast does not verify: fns without a
// spec, and an assume_correct fn. Verified code calls only those fns.
#![allow(dead_code)]

unsafe extern "C" {
    fn my_c_fn(x: u8) -> u8;
}

pub unsafe fn call_my_c_fn(x: u8) -> u8 {
    unsafe { my_c_fn(x) }
}

mod alloc {
    unsafe extern "Rust" {
        fn __rust_alloc(size: usize, align: usize) -> *mut u8;
    }

    pub unsafe fn alloc(size: usize, align: usize) -> *mut u8 {
        unsafe { __rust_alloc(size, align) }
    }
}

mod ffi {
    pub mod c_str {
        pub struct CString;

        impl CString {
            pub unsafe fn from_raw(ptr: *const u8) -> usize
            //@ req true;
            //@ ens true;
            //@ assume_correct
            {
                unsafe extern "C" {
                    fn strlen(s: *const u8) -> usize;
                }
                unsafe { strlen(ptr) }
            }
        }
    }
}

unsafe fn g(ptr: *const u8) -> usize
//@ req true;
//@ ens true;
{
    unsafe { ffi::c_str::CString::from_raw(ptr) }
}

fn main() {}
