// An impl fn for an enum whose postcondition does not imply the trait fn's
// postcondition must be rejected, since callers through the trait rely on the
// trait fn's spec.

trait Tr {
    unsafe fn m() -> i32;
    //@ req true;
    //@ ens result == 1; //~should_fail
}

enum E { A }

impl Tr for E {
    unsafe fn m() -> i32
    //@ req true;
    //@ ens result == 2;
    {
        2
    }
}

fn f() -> i32
//@ req true;
//@ ens result == 1;
{
    unsafe { <E as Tr>::m() }
}

fn main() {
    std::process::exit(f());
}
