// An impl fn written in a module that holds neither the impl's self type nor
// its trait, whose postcondition does not imply the trait fn's postcondition,
// must be rejected. (rustc names such an impl fn c::<impl Tr for E>::m.)

trait Tr {
    unsafe fn m() -> i32;
    //@ req true;
    //@ ens result == 1; //~should_fail
}

enum E { A }

mod c {
    impl crate::Tr for crate::E {
        unsafe fn m() -> i32
        //@ req true;
        //@ ens result == 2;
        {
            2
        }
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
