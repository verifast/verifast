// `T::MAX_SLICE_LEN` WITH unwind paths is refused: the spec of `std::mem::MAX_SLICE_LEN` has no `on_unwind_ens false`, so the
// translator cannot take the result of the call's outcome (that would skip the call's unwind path). Expected: a static error that
// says so, not a type mismatch or a crash. (With -ignore_unwind_paths it is supported.)
#![no_std]
#![allow(internal_features)]
#![feature(sized_type_properties)]
use core::mem::SizedTypeProperties;

pub fn max<T>() -> usize
//@ req true;
//@ ens result == std::mem::MAX_SLICE_LEN::<T>();
{
    T::MAX_SLICE_LEN
}
