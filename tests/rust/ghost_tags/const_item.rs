// A ghost command in the initializer of a const item in a fn body is not run by VeriFast (`assert false` passed). Must
// fail (run with `!`).
fn f() -> i32
//@ req true;
//@ ens true;
{
    const X: i32 = { //@ assert false;
        3 };
    X
}

fn main() { let _ = f(); }
