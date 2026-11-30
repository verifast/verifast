unsafe fn identity<T>(v: T) -> T
//@ req true;
//@ ens result == v;
//@ on_unwind_ens false;
{ v }
unsafe fn checked(v: u8) -> u8
//@ req true;
//@ ens result == v;
//@ on_unwind_ens false;
{ unsafe { identity/*@::<bool>@*/(v) } }
fn main() {}
