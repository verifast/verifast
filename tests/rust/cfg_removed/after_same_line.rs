// See cfg_removed_ghost_after_refused.rs: the ghost command on the line of the removed block.
fn main() {
    #[cfg(kani)] { let _y = 1; } /*@ assert false; @*/ //~should_fail
}
