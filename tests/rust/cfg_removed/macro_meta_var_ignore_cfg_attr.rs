// As macro_meta_var_ignore.rs, with `cfg_attr` and a block ghost command. Must fail (run with `!`).
#![feature(macro_metavar_expr)]
macro_rules! m { ($x:ident) => {
    fn f() -> i32
    //@ req true;
    //@ ens result == 0;
    {
        #[cfg_attr(all(), cfg(kani))] ${ignore($x)} /*@ assert true; @*/
        { return 0; }
        1
    }
} }
m!(z);
fn main() { let _ = f(); }
