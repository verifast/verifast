// Accepted under -skip_specless_fns: a specless impl fn of a trait fn without a spec is skipped (the trait fn is not declared
// either), and an impl fn with its own spec of a trait fn with a spec is verified and called through the trait.
#![allow(dead_code)]
trait T {
    unsafe fn m() -> i64;
    //@ req true;
    //@ ens result == 1;

    fn n() -> i64;
}

struct S;

impl T for S {
    unsafe fn m() -> i64
    //@ req true;
    //@ ens result == 1;
    {
        1
    }

    fn n() -> i64 {
        2
    }
}

fn f() -> i64
//@ req true;
//@ ens result == 1;
{
    unsafe { <S as T>::m() }
}

fn main() {}
