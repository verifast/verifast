// As prelude_fn.rs, with the name of a pure function of the prelude (ptr_len), so a spec item: refused at the call.
#![allow(dead_code)]

unsafe extern "C" {
    fn ptr_len(x: *const [u8]) -> usize;
}

unsafe fn f(s: *const [u8]) -> usize
//@ req true;
//@ ens true;
{
    unsafe { ptr_len(s) } //~should_fail
}

fn main() {}
