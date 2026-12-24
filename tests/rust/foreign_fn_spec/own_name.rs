// A root foreign fn that no other item's name reaches, called by its own name in a verified body. VeriFast has no contract for
// it, so the call is refused (before, as "No such function").
#![allow(dead_code)]

unsafe extern "C" {
    fn my_c_fn(x: u8) -> u8;
}

unsafe fn f(x: u8) -> u8
//@ req true;
//@ ens true;
{
    unsafe { my_c_fn(x) } //~should_fail
}

fn main() {}
