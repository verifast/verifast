// SOUNDNESS: VeriFast knows the items of the standard library by their paths, and takes `core::` for `std::`. Without
// -skip_specless_fns, the call of this crate's own `core::mem::size_of` (which returns 12345) was verified against the contract of
// std::mem::size_of, and f "proved" `result == 1`. The MIR exporter now refuses the module.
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

fn main() {
    let _ = f();
}
