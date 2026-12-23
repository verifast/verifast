// A ghost command written right after a statement that `#[cfg]` removes is in kept code, and must be run (here it is
// refused). Other shapes: cfg_removed/after_*.rs. See cfg_removed_ghost.rs.

fn main() {
    #[cfg(kani)] { let _y = 1; }
    /*@ assert false; @*/ //~should_fail
}
