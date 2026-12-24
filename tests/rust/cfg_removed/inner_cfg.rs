// A module file whose inner attribute removes it (see cfg_removed_ghost.rs): its ghost annotations do not exist.
#![cfg(kani)]

/*@
pred in_removed_file() = true;
@*/

pub fn removed_in_file() -> i32
//@ req true;
//@ ens false;
{
    0
}
