// Under -skip_specless_fns, the specless impl fn S::get of the trait fn Tr::get was skipped, but verified generic code calls it,
// by the contract of Tr::get (`result == 1`), while it returns 2.
#![allow(dead_code)]
trait Tr {
    unsafe fn get() -> i32;
    //@ req true;
    //@ ens result == 1;
}

struct S;

impl Tr for S {
    unsafe fn get() -> i32 { //~should_fail
        2
    }
}

unsafe fn g<X: Tr>() -> i32
//@ req true;
//@ ens result == 1;
{
    unsafe { X::get() }
}

unsafe fn f() -> i32
//@ req true;
//@ ens result == 1;
{
    unsafe { g::<S>() }
}

fn main() {}
