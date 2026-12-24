// `Option::unwrap_or` and `Option::ok_or` drop the argument they do not return (for Some), and that drop can panic
// (a T with a Drop impl that panics). What is refused. See option_drop_unwind.rs.
// The fns are `unsafe` only so that VeriFast does not also compare their contracts with the safe-fn contract.

// The drop of `d` can panic, so the call can unwind.
unsafe fn unwrap_or_no_unwind<T>(x: T, d: T) -> T
//@ req thread_token(?t) &*& <T>.own(t, d);
//@ ens thread_token(t);
//@ on_unwind_ens false; //~should_fail
{
    Some(x).unwrap_or(d)
}

unsafe fn ok_or_no_unwind<E>(x: u8, e: E) -> Result<u8, E>
//@ req thread_token(?t) &*& <E>.own(t, e);
//@ ens thread_token(t);
//@ on_unwind_ens false; //~should_fail
{
    Some(x).ok_or(e)
}

// Only None is excluded on the unwind path, not Some.
unsafe fn unwind_claims_none<T>(o: Option<T>, d: T) -> T
//@ req thread_token(?t) &*& <T>.own(t, d);
//@ ens thread_token(t);
//@ on_unwind_ens o == std::option::Option::None; //~should_fail
{
    let r = o.unwrap_or(d);
    //@ if o == std::option::Option::None { leak <T>.own(t, d); }
    r
}

// For Some, the argument is dropped: its ownership is gone.
unsafe fn ownership_gone<T>(x: T, d: T) -> T
//@ req thread_token(?t) &*& <T>.own(t, d);
//@ ens thread_token(t) &*& <T>.own(t, d); //~should_fail
//@ on_unwind_ens thread_token(t);
{
    Some(x).unwrap_or(d)
}

unsafe fn ok_or_ownership_gone<E>(x: u8, e: E) -> Result<u8, E>
//@ req thread_token(?t) &*& <E>.own(t, e);
//@ ens thread_token(t) &*& <E>.own(t, e); //~should_fail
//@ on_unwind_ens thread_token(t);
{
    Some(x).ok_or(e)
}

// The call takes the ownership, so it is needed.
unsafe fn no_ownership<T>(o: Option<T>, d: T) -> T
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    o.unwrap_or(d) //~should_fail
}

// The thread token is needed.
unsafe fn no_thread_token<T>(o: Option<T>, d: T) -> T
//@ req <T>.own(?t, d);
//@ ens true;
//@ on_unwind_ens true;
{
    o.unwrap_or(d) //~should_fail
}

// A struct with a field that needs drop (a Box, whose drop could be a panicking one's for all the spec knows): the spec
// applies, and the call can unwind.
struct P(Box<u8>);

unsafe fn struct_no_unwind(x: P, e: P) -> P
//@ req thread_token(?t) &*& <P>.own(t, e);
//@ ens thread_token(t);
//@ on_unwind_ens false; //~should_fail
{
    Some(x).unwrap_or(e)
}

// The value for a type without drop glue is exact: it is not the other one.
unsafe fn wrong_value(o: Option<u32>) -> u32
//@ req o == std::option::Option::Some(3);
//@ ens result == 5; //~should_fail
//@ on_unwind_ens false;
{
    o.unwrap_or(5)
}

fn main() {}
