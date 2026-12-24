// Accepted: under -skip_specless_fns, a specless impl fn of a trait is skipped, and a verified fn calls it through the trait,
// by the trait fn's contract, which the impl fn inherits.
trait T {
    unsafe fn m() -> i64;
    //@ req true;
    //@ ens result == 1;
}

struct S;

impl T for S {
    unsafe fn m() -> i64 {
        1
    }
}

fn f() -> i64
//@ req true;
//@ ens result == 1;
{
    unsafe { <S as T>::m() }
}

fn main() {}
