// See cfg_removed_ghost_after_refused.rs: in a match arm's block.
fn main() {
    let e = 1;
    match e {
        1 => { #[cfg(kani)] { let _y = 1; } /*@ assert false; @*/ } //~should_fail
        _ => {}
    }
}
