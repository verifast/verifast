// The trait, the self type and the impl are each in a different module, the
// impl nested two deep. An impl fn whose postcondition does not imply the
// trait fn's postcondition must be rejected.

mod a {
    pub trait Tr {
        unsafe fn m() -> i32;
        //@ req true;
        //@ ens result == 1; //~should_fail
    }
}

mod b {
    pub enum E { A }
}

mod c {
    pub mod d {
        impl crate::a::Tr for crate::b::E {
            unsafe fn m() -> i32
            //@ req true;
            //@ ens result == 2;
            {
                2
            }
        }
    }
}

fn f() -> i32
//@ req true;
//@ ens result == 1;
{
    unsafe { <b::E as a::Tr>::m() }
}

fn main() {
    std::process::exit(f());
}
