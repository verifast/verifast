// The tag statement may only be written by VeriFast: one written in the code is paired with a ghost command on its
// line. Must fail (run with `!`).
fn f() -> i32
//@ req true;
//@ ens true;
{
    crate::VeriFast_ghost_command(); //@ assert true;
    1
}

fn main() { let _ = f(); }
