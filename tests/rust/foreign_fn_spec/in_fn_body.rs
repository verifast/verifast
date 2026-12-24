// As prelude_fn.rs, with the extern block inside the verified fn's body. The foreign fn's path is then f::reborrow_str_ref, which
// no spec file declares. Refused at the call, as is every use of a foreign fn of this crate in a verified body.
#![allow(dead_code)]

unsafe fn f(s: &'static str) -> &'static str
//@ req true;
//@ ens result == s;
{
    unsafe extern "Rust" {
        fn reborrow_str_ref(x: &'static str) -> &'static str;
    }
    unsafe { reborrow_str_ref(s) } //~should_fail
}

fn main() {}
