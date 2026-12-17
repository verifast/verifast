// `T::IS_ZST` and `T::LAYOUT` as values, verified WITH unwind paths (no -ignore_unwind_paths). The translator turns them into calls
// of `std::mem::IS_ZST::<T>()` and `std::alloc::Layout::new::<T>()`, whose specs say `on_unwind_ens false`; with unwind paths such a
// call's value is a `fn_outcome`, of which the translator takes the result (as for any other constant). Before, the result was not
// taken: "Type mismatch. Actual: fn_outcome<bool>. Expected: bool."
// no_std, as in the standard library itself: there the constants' path is `core::mem::SizedTypeProperties::...`.
#![no_std]
#![allow(internal_features)]
#![feature(sized_type_properties)]
use core::mem::SizedTypeProperties;
use core::alloc::Layout;

pub fn which<T>(n: usize) -> usize
//@ req true;
//@ ens result == if std::mem::size_of::<T>() == 0 { 0 } else { n };
//@ on_unwind_ens false;
{
    if T::IS_ZST { 0 } else { n }
}

// The value is the real one, not an arbitrary bool: a wrong postcondition is refused.
pub fn which_wrong<T>(n: usize) -> usize
//@ req true;
//@ ens result == n; //~should_fail
//@ on_unwind_ens false;
{
    if T::IS_ZST { 0 } else { n }
}

// The unit type is zero-sized, so `n` is never returned.
pub fn unit_is_zst(n: usize) -> usize
//@ req true;
//@ ens result == 0;
//@ on_unwind_ens false;
{
    if <() as SizedTypeProperties>::IS_ZST { 0 } else { n }
}

pub fn u32_is_zst(n: usize) -> usize
//@ req true;
//@ ens result == 0; //~should_fail
//@ on_unwind_ens false;
{
    if <u32 as SizedTypeProperties>::IS_ZST { 0 } else { n }
}

// unsafe: a safe fn would also have to show the ownership of the Layout it returns.
pub unsafe fn layout<T>() -> Layout
//@ req true;
//@ ens result == std::alloc::Layout::new::<T>();
//@ on_unwind_ens false;
{
    T::LAYOUT
}
