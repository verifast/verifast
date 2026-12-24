// An impl for i32 written in a module, called through generic code, whose
// postcondition does not imply the trait fn's postcondition, must be
// rejected.

trait Tr {
    unsafe fn m() -> i32;
    //@ req true;
    //@ ens result == 1; //~should_fail
}

mod c {
    impl crate::Tr for i32 {
        unsafe fn m() -> i32
        //@ req true;
        //@ ens result == 2;
        {
            2
        }
    }
}

unsafe fn g<X: Tr>() -> i32
//@ req true;
//@ ens result == 1;
{
    X::m()
}

fn f() -> i32
//@ req true;
//@ ens result == 1;
{
    unsafe { g::<i32>() }
}

fn main() {
    std::process::exit(f());
}
