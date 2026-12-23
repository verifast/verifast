// A cfg-removed fn's contract does not land on the kept fn after it: the kept fn keeps exactly its own contract, which is
// checked (and refused here), and the removed fn's `ens false` is not assumed anywhere. See cfg_removed_ghost.rs.

#[cfg(kani)]
fn removed() -> i32
//@ req true;
//@ ens result == 1;
{
    1
}

fn kept() -> i32
//@ req true;
//@ ens result == 1; //~should_fail
{
    0
}

#[cfg(kani)]
unsafe fn removed_false() -> i32
//@ req true;
//@ ens false;
{
    0
}

unsafe fn kept_after_false() -> i32
//@ req true;
//@ ens result == 0;
{
    0
}

fn main() {
    let x = unsafe { kept_after_false() };
    //@ assert false; //~should_fail
}
