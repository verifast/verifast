// In the body of a macro_rules, `${ignore($x)}` expands to nothing. The token before the ghost command tag is the `}`
// of `${..}`, but after expansion `#[cfg(kani)]` was the attribute of the tag, so the block that rustc removes was
// verified: `ens result == 0` passed, while f() is 1. A tag in or right after a `${..}` is refused. Must fail (run with
// `!`).
#![feature(macro_metavar_expr)]
macro_rules! m { ($x:ident) => {
    fn f() -> i32
    //@ req true;
    //@ ens result == 0;
    {
        #[cfg(kani)] ${ignore($x)} //@ assert true;
        { return 0; }
        1
    }
} }
m!(z);
fn main() { let _ = f(); }
