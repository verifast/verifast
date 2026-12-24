// Under -skip_specless_fns, a specless impl fn of a trait fn with a spec was skipped, and a verified fn called it through the
// trait, by the trait fn's contract (`result == 1`), which the impl fn inherits but was never checked against: it returns 2.
// It is refused: verified code relies on the contract it inherits.
trait T {
    unsafe fn m() -> i64;
    //@ req true;
    //@ ens result == 1;
}

struct S;

impl T for S {
    unsafe fn m() -> i64 { //~should_fail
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
