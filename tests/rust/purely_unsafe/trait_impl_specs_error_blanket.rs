// A blanket impl fn whose postcondition does not imply the trait fn's
// postcondition must be rejected.

trait Tr {
    unsafe fn m() -> i32;
    //@ req true;
    //@ ens result == 1; //~should_fail
}

impl<X> Tr for X {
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
    unsafe { <u8 as Tr>::m() }
}

fn main() {
    std::process::exit(f());
}
