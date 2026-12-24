// The fn g in the fn f, which has no spec, got the spec of the fn g of the trait f: both are f::g.
#![allow(dead_code, non_camel_case_types)]
pub unsafe trait f {
    unsafe fn g(x: u8) -> u8;
    //@ req true;
    //@ ens result == 0;
}

pub unsafe fn f()
//@ req true;
//@ ens true;
{
    unsafe fn g<T>(_x: u8) -> u8 { 1 } //~should_fail
    let r = g::<u8>(5);
    if r != 0 { *(8 as *mut u8) = 1; }
}

fn main() {}
