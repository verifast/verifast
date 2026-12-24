// SOUNDNESS: as root_prelude_fn.rs, in a module `core`. Its specless fn `core::mem::size_of` was called by the contract of
// std::mem::size_of (`result == std::mem::size_of::<T>()`), and f "proved" `result == 1`, though the body returns 12345.
// The MIR exporter now refuses the module (see std_lookalike/core_module_noflag.rs), with and without -skip_specless_fns.
#![allow(dead_code)]

mod core { //~should_fail
    pub mod mem {
        pub fn size_of<T>() -> usize {
            12345
        }
    }
}

fn f() -> usize
//@ req true;
//@ ens result == 1;
{
    crate::core::mem::size_of::<u8>()
}

fn main() {}
