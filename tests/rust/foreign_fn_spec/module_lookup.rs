// A call of a root foreign fn from code in module m, where m has a verified fn of the same name. The call's name, `labs`, is
// looked up in m first, so the call got m::labs's contract (`result == 1`), while libc's labs(-5) returns 5. Refused at the call.
#![allow(dead_code)]

unsafe extern "C" {
    fn labs(x: i64) -> i64;
}

mod m {
    pub fn labs(_x: i64) -> i64
    //@ req true;
    //@ ens result == 1;
    //@ on_unwind_ens false;
    {
        1
    }

    pub unsafe fn f() -> i64
    //@ req true;
    //@ ens result == 1;
    {
        unsafe { crate::labs(-5) } //~should_fail
    }
}

fn main() {}
