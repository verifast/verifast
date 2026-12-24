// A ghost command in the length of an array `[x; ..]` is not part of the fn's body, so VeriFast would never run it.
// It is refused. Must fail (run with `!`).
fn f() -> usize
//@ req true;
//@ ens true;
{
    let a = [0u8; { //@ assert true;
        3 }];
    a.len()
}
fn main() { let _ = f(); }
