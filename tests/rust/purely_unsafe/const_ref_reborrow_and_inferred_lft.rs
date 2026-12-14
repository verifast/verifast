// Regression test for promoted const-ref reborrowing and scope-checked inferred lifetime resolution.

unsafe fn use_ref<'a>(r: &'a u32)
//@ req [_]ref_initialized(r);
//@ ens true;
{
    let _ = r;
}

unsafe fn reborrow_promoted_const_ref() -> &'static u32
//@ req thread_token(?t);
//@ ens thread_token(t) &*& <&'static u32>.own(t, result);
{
    let r: &u32 = &42u32;
    use_ref(r);
    r
}

unsafe fn write_via_ptr_write<'a>(slot: *mut &'a mut u32, r: &'a mut u32)
//@ req *slot |-> _;
//@ ens *slot |-> r;
{
    let p = slot;
    core::ptr::write(p, r);
}

// The lifetime argument of the call below is inferred and resolved to 'a; it is a lifetime variable.
struct Pair<'a, K, V> {
    k: &'a K,
    v: &'a mut V,
}

impl<'a, K, V> Pair<'a, K, V> {
    unsafe fn into_kv(self) -> (&'a K, &'a mut V)
    //@ req true;
    //@ ens true;
    {
        (self.k, self.v)
    }
}

struct Handle<'a, K, V> {
    p: Pair<'a, K, V>,
}

impl<'a, K, V> Handle<'a, K, V> {
    unsafe fn into_kv(self) -> (&'a K, &'a mut V)
    //@ req true;
    //@ ens true;
    {
        unsafe { self.p.into_kv() }
    }
}
