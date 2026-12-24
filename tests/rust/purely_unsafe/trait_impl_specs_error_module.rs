// An impl fn inside a module, for a struct of that module, whose postcondition
// does not imply the trait fn's postcondition must be rejected.

mod m {
    pub trait Tr {
        unsafe fn m() -> i32;
        //@ req true;
        //@ ens result == 1; //~should_fail
    }

    pub struct S;

    impl Tr for S {
        unsafe fn m() -> i32
        //@ req true;
        //@ ens result == 2;
        {
            2
        }
    }
}

unsafe fn g<X: m::Tr>() -> i32
//@ req true;
//@ ens result == 1;
{
    X::m()
}

fn main() {
    unsafe {
        std::process::exit(g::<m::S>());
    }
}
