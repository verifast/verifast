// A ghost command after an inner attribute at the start of a fn body is accepted: the attribute is that of the fn.
fn f() -> i32
//@ req true;
//@ ens result == 1;
{
    #![allow(unused)]
    //@ assert true;
    1
}

fn g(x: i32) -> i32
//@ req true;
//@ ens result == x;
{
    #![allow(unused_parens)]
    /*@ assert true; @*/
    let y = (x);
    //@ assert y == x;
    y
}

fn main() {
    let _ = f();
    let _ = g(1);
}
