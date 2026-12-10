#![feature(core_intrinsics)]
#![allow(internal_features)]

unsafe fn add_ov_u32(a: u32, b: u32) -> (u32, bool)
//@ req true;
//@ ens if a + b <= u32::MAX { result.0 == a + b && !result.1 } else { result.1 };
{
    std::intrinsics::add_with_overflow(a, b)
}

unsafe fn sub_ov_usize(a: usize, b: usize) -> (usize, bool)
//@ req true;
//@ ens if a >= b { result.0 == a - b && !result.1 } else { result.1 };
{
    std::intrinsics::sub_with_overflow(a, b)
}

unsafe fn mul_ov_u32(a: u32, b: u32) -> (u32, bool)
//@ req true;
//@ ens if 0 <= a * b && a * b <= u32::MAX { result.0 == a * b && !result.1 } else { result.1 };
{
    std::intrinsics::mul_with_overflow(a, b)
}
