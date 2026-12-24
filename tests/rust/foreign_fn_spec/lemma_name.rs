// As prelude_fn.rs, with the name of a lemma of the prelude (assume): refused at the call, as the name of a spec item.
#![allow(dead_code)]

unsafe extern "C" {
    fn assume(b: bool);
}

unsafe fn f()
//@ req true;
//@ ens false;
{
    unsafe { assume(false) } //~should_fail
}

fn main() {}
