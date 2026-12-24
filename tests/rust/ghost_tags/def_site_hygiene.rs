// The same as local_hygiene.rs with `macro` items: `a::m!()` and `b::m!()` both expand to `helper()`, which resolves
// in the module of the macro: a::helper (1) with the tags, b::helper (0) without them. Must fail (run with `!`).
#![feature(decl_macro)]
mod a {
    pub fn helper() -> i32
    //@ req true;
    //@ ens result == 1;
    { 1 }
    pub macro m() { helper() }
}
mod b {
    pub fn helper() -> i32
    //@ req true;
    //@ ens result == 0;
    { 0 }
    pub macro m() { helper() }
}
fn f() -> i32
//@ req true;
//@ ens result == 1;
{
    macro_rules! pick {
        (crate :: $($t:tt)*) => { a::m!() };
        ($($t:tt)*) => { b::m!() };
    }
    macro_rules! call { ($bang:tt) => {
        pick $bang { //@ assert true;
        }
    } }
    call!(!)
}
fn main() { let _ = f(); }
