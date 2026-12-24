// `intrinsics::wrapping_add`, `wrapping_sub` and `wrapping_mul`, and the integer methods `wrapping_add`, `wrapping_sub` and
// `wrapping_mul`, wrap: they never overflow, and the result is the value of the type congruent to the mathematical one
// modulo 2^N. Exact for add and sub; for mul exact when in range (otherwise some value of the type). rustc lowers the
// intrinsic to MIR's `Add` (Sub, Mul) before the MIR is exported, the same operator as a plain `+`, whose overflow is still
// refused (see the exporter's wrapping_intrinsics.rs, and wrapping_intrinsics_refused.rs). The fns with a precondition are
// `unsafe` only so that VeriFast does not also compare their contracts with the safe-fn contract.
#![feature(core_intrinsics)]
#![allow(internal_features)]

// std's body of `usize::wrapping_sub`, word for word, against the spec of `usize::wrapping_sub` in std/lib.rsspec.
fn usize_wrapping_sub(a: usize, b: usize) -> usize
//@ req true;
//@ ens result == std::num::wrapping_sub_usize(a, b);
//@ on_unwind_ens false;
{
    core::intrinsics::wrapping_sub(a, b)
}

fn sub_u8(a: u8, b: u8) -> u8
//@ req true;
//@ ens result == if b <= a { a - b } else { a - b + 256 };
//@ on_unwind_ens false;
{
    core::intrinsics::wrapping_sub(a, b)
}

fn add_u8(a: u8, b: u8) -> u8
//@ req true;
//@ ens result == if a + b <= 255 { a + b } else { a + b - 256 };
//@ on_unwind_ens false;
{
    core::intrinsics::wrapping_add(a, b)
}

fn add_i32(a: i32, b: i32) -> i32
//@ req true;
//@ ens result == if a + b > i32::MAX { a + b - 4294967296 } else if a + b < i32::MIN { a + b + 4294967296 } else { a + b };
//@ on_unwind_ens false;
{
    core::intrinsics::wrapping_add(a, b)
}

// In range, mul is exact; otherwise it is a value of the type.
unsafe fn mul_u16(a: u16, b: u16) -> u16
//@ req a == 300 &*& b == 200;
//@ ens result == 60000;
//@ on_unwind_ens false;
{
    core::intrinsics::wrapping_mul(a, b)
}

// The methods.
fn method_sub_u32(x: u32, y: u32) -> u32
//@ req true;
//@ ens result == if y <= x { x - y } else { x - y + 4294967296 };
//@ on_unwind_ens false;
{
    x.wrapping_sub(y)
}

fn method_sub_usize(x: usize, y: usize) -> usize
//@ req true;
//@ ens result == std::num::wrapping_sub_usize(x, y);
//@ on_unwind_ens false;
{
    x.wrapping_sub(y)
}

fn method_add_i8(x: i8, y: i8) -> i8
//@ req true;
//@ ens result == if x + y > 127 { x + y - 256 } else if x + y < -128 { x + y + 256 } else { x + y };
//@ on_unwind_ens false;
{
    x.wrapping_add(y)
}

fn method_add_u64(x: u64, y: u64) -> u64
//@ req true;
//@ ens result == if x + y <= u64::MAX { x + y } else { x + y - u64::MAX - 1 };
//@ on_unwind_ens false;
{
    x.wrapping_add(y)
}

unsafe fn method_mul_u64(x: u64, y: u64) -> u64
//@ req x == 1000000 &*& y == 3000000;
//@ ens result == 3000000000000;
//@ on_unwind_ens false;
{
    x.wrapping_mul(y)
}

// The examples of the std docs.
fn examples()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let a = 100u8.wrapping_sub(101);
    //@ assert a == 255;
    let b = 200u8.wrapping_add(100);
    //@ assert b == 44;
    let c = (-128i8).wrapping_sub(1);
    //@ assert c == 127;
    let d = core::intrinsics::wrapping_sub(0usize, 1);
    //@ assert d == usize::MAX;
}

// A wrapping call and a plain operator in one fn: only the call wraps; the plain `+` is in range here.
unsafe fn mixed(a: u8, b: u8) -> u8
//@ req a <= 100 &*& b <= 100;
//@ ens result == if a + b == 0 { 255 } else { a + b - 1 };
//@ on_unwind_ens false;
{
    let x = a + b;
    core::intrinsics::wrapping_sub(x, 1u8)
}

fn main() {}
