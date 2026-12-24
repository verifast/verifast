// `Option::unwrap_or` and `Option::ok_or` drop the argument they do not return (for Some), and that drop can panic. Their
// specs (bin/rust/std/lib.rsspec) take the argument's ownership and allow an unwind for Some only. For a type without drop
// glue (integers, bool, references, raw pointers, ...: type_is_trivially_droppable in the MIR translator; or a struct or
// enum of this crate with no Drop impl whose fields are all such types: drop_free), the call is
// its value (std::option::unwrap_or_value, ok_or_value), which needs nothing and does not unwind. What is allowed.
// See option_drop_unwind_refused.rs.
// The fns are `unsafe` only so that VeriFast does not also compare their contracts with the safe-fn contract.

// Types without drop glue: neither the thread token nor the ownership is needed, and there is no unwind (as before the fix).
unsafe fn get_or(o: Option<u32>) -> u32
//@ req true;
//@ ens match o { Option::None => result == 5, Option::Some(v) => result == v };
//@ on_unwind_ens false;
{
    o.unwrap_or(5)
}

unsafe fn get_ok(o: Option<i64>) -> Result<i64, u16>
//@ req true;
//@ ens match o { Option::None => result == std::result::Result::Err(7), Option::Some(v) => result == std::result::Result::Ok(v) };
//@ on_unwind_ens false;
{
    o.ok_or(7)
}

unsafe fn get_ptr(o: Option<*mut u8>, d: *mut u8) -> *mut u8
//@ req true;
//@ ens match o { Option::None => result == d, Option::Some(v) => result == v };
//@ on_unwind_ens false;
{
    o.unwrap_or(d)
}

unsafe fn get_ptr_ok(o: Option<u8>, e: *const u8) -> Result<u8, *const u8>
//@ req true;
//@ ens match o { Option::None => result == std::result::Result::Err(e), Option::Some(v) => result == std::result::Result::Ok(v) };
//@ on_unwind_ens false;
{
    o.ok_or(e)
}

// A struct of this crate without a Drop impl and without fields that need drop (also generic: PhantomData<T> needs none).
struct Q<T> { x: u8, p: *const u8, m: std::marker::PhantomData<T> }

unsafe fn get_struct<T>(o: Option<Q<T>>, d: Q<T>) -> Q<T>
//@ req true;
//@ ens match o { Option::None => result == d, Option::Some(v) => result == v };
//@ on_unwind_ens false;
{
    o.unwrap_or(d)
}

// A type with drop glue: for None nothing is dropped, so there is no unwind, and the ownership of the argument comes back.
unsafe fn none_no_unwind<T>(d: T) -> T
//@ req thread_token(?t) &*& <T>.own(t, d);
//@ ens thread_token(t) &*& <T>.own(t, result) &*& result == d;
//@ on_unwind_ens false;
{
    None.unwrap_or(d)
}

unsafe fn none_no_unwind_ok<E>(e: E) -> Result<u8, E>
//@ req thread_token(?t) &*& <E>.own(t, e);
//@ ens thread_token(t) &*& <E>.own(t, e) &*& result == std::result::Result::Err(e);
//@ on_unwind_ens false;
{
    None.ok_or(e)
}

// For Some, the drop of `d` can panic; the caller gets the thread token back, and knows that it was Some.
unsafe fn some_may_unwind<T>(o: Option<T>, d: T) -> T
//@ req thread_token(?t) &*& <T>.own(t, d);
//@ ens thread_token(t) &*& match o { Option::None => result == d &*& <T>.own(t, d), Option::Some(v) => result == v };
//@ on_unwind_ens thread_token(t) &*& o != std::option::Option::None;
{
    o.unwrap_or(d)
}

fn main() {}
