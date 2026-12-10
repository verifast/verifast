#![feature(core_intrinsics)]
#![allow(internal_features)]

pub fn add_ov(a: usize, b: usize) -> (usize, bool) {
    std::intrinsics::sub_with_overflow(a, b)
}
