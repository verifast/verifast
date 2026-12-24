// A ghost command in the arguments of a macro is refused ("Ghost commands are not supported in the arguments of a
// macro"): which tokens the macro gets can matter. Here the macro's output has `#[cfg(kani)]` on the ghost command's
// tag, so the block that rustc removes was compiled and VeriFast proved `ens result == 0` (real rustc: f returns 1).
// Must fail (run with `!`). See cfg_removed_attr_ghost_refused.rs.
macro_rules! wrap {
    ($($t:tt)*) => { $($t)* };
}

fn f() -> i32
//@ req true;
//@ ens result == 0;
{
    wrap! {
        #[cfg(kani)]
        //@ assert true;
        { return 0; }
    }
    1
}

fn main() {
    let _ = f();
}
