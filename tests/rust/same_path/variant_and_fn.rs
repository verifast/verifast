// A call of the fn g in the fn f, which has no spec, was taken for the constructor g of the enum f: both are f::g.
#![allow(dead_code, non_camel_case_types)]
pub enum f { g(u8), h }

pub unsafe fn f()
//@ req true;
//@ ens true;
{
    unsafe fn g(_x: u8) -> crate::f { crate::f::h } //~should_fail
    let r = g(5);
    match r { crate::f::g(_) => {} crate::f::h => { *(8 as *mut u8) = 1; } }
}

fn main() {}
