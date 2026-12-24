// The trait Tr in the fn f, which has no spec, got the spec of the trait Tr in the module f: both are f::Tr.
#![allow(dead_code)]
pub mod f {
    pub unsafe trait Tr {
        unsafe fn g(x: u8) -> u8;
        //@ req true;
        //@ ens result == 0;
    }
}

pub unsafe fn f()
//@ req true;
//@ ens true;
{
    unsafe trait Tr { //~should_fail
        unsafe fn g(x: u8) -> u8;
    }
    unsafe impl Tr for u8 { unsafe fn g(_x: u8) -> u8 { 1 } }
    let r = <u8 as Tr>::g(5);
    if r != 0 { *(8 as *mut u8) = 1; }
}

fn main() {}
