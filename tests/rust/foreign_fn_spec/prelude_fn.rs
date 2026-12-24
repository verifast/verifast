// SOUNDNESS (a foreign fn with the name of a spec item). A fn of this crate declared in an extern block has no body and no spec.
// A call of it was looked up by its name, reborrow_str_ref, which is the prelude's (aliasing.rsspec) trusted helper for the
// translator's own reborrows (`ens result == x`), and f "proved" `result == s` whatever the linked symbol returns.
// With and without -skip_specless_fns.
#![allow(dead_code)]

unsafe extern "Rust" {
    fn reborrow_str_ref(x: &'static str) -> &'static str;
}

unsafe fn f(s: &'static str) -> &'static str
//@ req true;
//@ ens result == s;
{
    unsafe { reborrow_str_ref(s) } //~should_fail
}

fn main() {}
