// See cfg_removed_ghost_after_refused.rs: after a removed `while`.
fn main() {
    #[cfg(kani)] while false {}
    /*@ assert false; @*/ //~should_fail
}
