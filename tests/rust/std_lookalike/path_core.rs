// As core_module_noflag.rs, with the module `core` in another file (`#[path]`).
#![allow(dead_code)]

#[path = "path_core_inc.rs"]
mod core; //~should_fail

fn f() -> usize
//@ req true;
//@ ens result == 1;
{
    crate::core::mem::size_of::<u8>()
}

fn main() {}
