// See cfg_removed_ghost_after_refused.rs: after a removed `unsafe` block.
fn main() {
    #[cfg(kani)] unsafe { let _y = 1; }
    /*@ assert false; @*/ //~should_fail
}
