#![feature(core_intrinsics)]
#![allow(internal_features)]

pub fn add_ov(a: usize, b: usize) -> (usize, bool)
//@ req true;
//@ ens true;
{
    std::intrinsics::add_with_overflow(a, b)
}
