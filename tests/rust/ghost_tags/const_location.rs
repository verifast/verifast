// A const item after a ghost command on the same line reads the column of its own `Location::caller()`. The tag shifts
// that column by its length, so the value differs from rustc's (41). Must fail (run with `!`).
fn f() -> u32
//@ req true;
//@ ens result == 73;
{
    /*@ assert true; @*/ const N: u32 = std::panic::Location::caller().column(); N
}
fn main() { let _ = f(); }
