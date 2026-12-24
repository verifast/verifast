// A foreign fn declared in the body of fn f has the path f::labs, and so does the verified fn labs of module f (a module and a
// fn can have the same name). The call got the verified fn's contract (`result == 1`), while libc's labs(-5) returns 5. Refused
// at the call, and (first) at the foreign fn, as two items with the same path.
#![allow(dead_code)]

mod f {
    pub fn labs(_x: i64) -> i64
    //@ req true;
    //@ ens result == 1;
    {
        1
    }
}

unsafe fn f() -> i64
//@ req true;
//@ ens result == 1;
{
    unsafe extern "C" {
        fn labs(x: i64) -> i64; //~should_fail
    }
    unsafe { labs(-5) }
}

fn main() {}
