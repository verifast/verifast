// `column!()` after a ghost command on the same line sees the tag's bytes, so its value differs from rustc's. Must
// fail (run with `!`).
fn f() -> u32
//@ req true;
//@ ens true;
{
    /*@ assert true; @*/ let c = column!(); c
}

fn main() { let _ = f(); }
