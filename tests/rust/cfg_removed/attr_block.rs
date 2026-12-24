// See cfg_removed_attr_ghost_refused.rs: the attribute is that of a block (real rustc: f returns 1). Must fail.
fn f() -> i32
//@ req true;
//@ ens result == 0;
{
    #[cfg(kani)]
    //@ assert true;
    {
        return 0;
    }
    1
}

fn main() {
    let _ = f();
}
