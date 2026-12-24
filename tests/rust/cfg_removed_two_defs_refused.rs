// Two definitions of f, one per setting of `kani`. Without flags the not(kani) one is compiled: x == 0, and the removed
// one's `ens result == 1` is not assumed, so the assert is refused. See cfg_removed_two_defs.rs.

#[cfg(kani)]
fn f() -> i32
//@ req true;
//@ ens result == 1;
{
    1
}

#[cfg(not(kani))]
fn f() -> i32
//@ req true;
//@ ens result == 0;
{
    0
}

fn main() {
    let x = f();
    //@ assert x == 1; //~should_fail
}
