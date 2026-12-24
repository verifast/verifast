// Two statics with the same path.
#![allow(dead_code)]
pub mod f {
    pub static A: u32 = 1;
}

pub unsafe fn f() -> bool
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == true;
{
    static A: u32 = 2; //~should_fail
    let p = &raw const A;
    let q = &raw const crate::f::A;
    p as usize == q as usize
}

fn main() {}
