// An impl fn for a generic struct whose precondition is not implied by the
// trait fn's precondition must be rejected.

trait Tr {
    unsafe fn m(x: i32) -> i32;
    //@ req true;
    //@ ens result == x;
}

struct W<T>(T);

impl<T> Tr for W<T> {
    unsafe fn m(x: i32) -> i32
    //@ req x == 0; //~should_fail
    //@ ens result == x;
    {
        x
    }
}

unsafe fn g<X: Tr>() -> i32
//@ req true;
//@ ens result == 5;
{
    X::m(5)
}

fn main() {
    unsafe {
        std::process::exit(g::<W<u8>>());
    }
}
