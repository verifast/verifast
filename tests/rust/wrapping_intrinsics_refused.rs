// `intrinsics::wrapping_sub` and the like wrap, and a plain operator is still checked for overflow. What is refused.
// See wrapping_intrinsics.rs. The fns with a precondition are `unsafe` only so that VeriFast does not also compare their
// contracts with the safe-fn contract.
#![feature(core_intrinsics)]
#![allow(internal_features)]

// The result is not the mathematical difference when it wraps.
unsafe fn sub_claims_math(x: u32, y: u32) -> u32
//@ req x < y;
//@ ens result == x - y; //~should_fail
//@ on_unwind_ens false;
{
    core::intrinsics::wrapping_sub(x, y)
}

unsafe fn method_sub_claims_math(x: u32, y: u32) -> u32
//@ req x < y;
//@ ens result == x - y; //~should_fail
//@ on_unwind_ens false;
{
    x.wrapping_sub(y)
}

unsafe fn add_claims_math(x: u8, y: u8) -> u8
//@ req x == 200 &*& y == 100;
//@ ens result == 300; //~should_fail
//@ on_unwind_ens false;
{
    core::intrinsics::wrapping_add(x, y)
}

unsafe fn method_add_claims_math(x: i8, y: i8) -> i8
//@ req x == 127 &*& y == 1;
//@ ens result == 128; //~should_fail
//@ on_unwind_ens false;
{
    x.wrapping_add(y)
}

// Out of range, mul is not the mathematical product (nor, here, anything proved beyond the type's limits).
unsafe fn mul_claims_math(x: u8, y: u8) -> u8
//@ req x == 16 &*& y == 16;
//@ ens result == 256; //~should_fail
//@ on_unwind_ens false;
{
    core::intrinsics::wrapping_mul(x, y)
}

// The plain operators are still refused when they can overflow, also next to a wrapping call.
fn plain_sub(x: u32, y: u32) -> u32
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let w = core::intrinsics::wrapping_sub(x, y);
    x - y //~should_fail
}

fn plain_add_in_arg(x: u8, y: u8) -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    core::intrinsics::wrapping_add(x + y, 1) //~should_fail
}

// A macro that makes both from one span: the plain `-` in the macro's own code is still refused.
macro_rules! both {
    ($x:expr, $y:expr) => { (core::intrinsics::wrapping_sub($x, $y), $x - $y) }; //~should_fail
}

fn macro_both(x: u8, y: u8) -> u8
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let (a, b) = both!(x, y);
    a
}

fn main() {}
