// A ghost declaration in a cfg-removed module does not exist. Before, it was declared in the enclosing module, and this
// was accepted. See cfg_removed_ghost.rs.

#[cfg(kani)]
mod verify {
    /*@
    pred hidden() = true;
    @*/
}

fn main() {
    //@ close hidden(); //~should_fail
    //@ open hidden();
}
