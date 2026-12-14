// At a call f(r) of a closure f: F with F: FnOnce(&'a u8), rustc has erased the lifetime in the
// closure's argument type, so the call's type argument Args is (&'_ u8,), where '_ is an inference
// variable, and its result type is <F as FnOnce<(&'_ u8,)>>::Output. When VeriFast resolves that
// projection using the bound on F, which it finds by ignoring the lifetimes of references, it must also
// bind '_ to 'a. Otherwise Args keeps an unresolved lifetime and gets a typeid other than that of
// (&'a u8,), and the call's precondition <Args>.own(t, args) does not match the chunk given below.

#![allow(dead_code)]

unsafe fn call_with_ref<'a, F: FnOnce(&'a u8)>(f: F, r: &'a u8)
//@ req thread_token(?t) &*& <F>.own(t, f) &*& <std_tuple_1_<&'a u8>>.own(t, std_tuple_1_::<&'a u8> { 0: r });
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    f(r);
    //@ open_tuple_0_own(t);
}

fn main() {}
