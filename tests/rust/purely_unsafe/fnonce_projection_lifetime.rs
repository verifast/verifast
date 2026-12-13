// At a call of a closure, rustc has erased the lifetimes in the closure's argument types, so the
// type of the result is <F as FnOnce<(Wrapper<'_>,)>>::Output, where '_ is an inference variable.
// VeriFast resolves it to the Output type given by the bound on F.

#![allow(dead_code)]

pub struct Wrapper<'a> {
    r: &'a u8,
}

unsafe fn call_with_ref<'a, F: FnOnce(&'a u8)>(f: F, r: &'a u8)
//@ req thread_token(?t) &*& <F>.own(t, f) &*& <std_tuple_1_<&'a u8>>.own(t, std_tuple_1_::<&'a u8> { 0: r });
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    f(r);
    //@ open_tuple_0_own(t);
}

unsafe fn call_with_wrapper<'a, F: FnOnce(Wrapper<'a>)>(f: F, w: Wrapper<'a>)
//@ req thread_token(?t) &*& <F>.own(t, f) &*& <std_tuple_1_<Wrapper<'a>>>.own(t, std_tuple_1_::<Wrapper<'a>> { 0: w });
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    f(w);
    //@ open_tuple_0_own(t);
}

fn main() {}
