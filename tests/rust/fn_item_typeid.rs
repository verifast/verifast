// item::<u8> and item::<u64> have different types, but VeriFast's type for a fn item leaves out the generic arguments.
// The fn_type below has the path of the fn item. It must not lend its typeid to the fn item's type: if it did,
// Option<item::<u8>> and Option<item::<u64>> (and the fn_type) would all share one typeid. The facts VeriFast derives
// from that (for example equal sizes) happen to be true here, because fn items are zero-sized, but the typeid is
// wrong. Taking the typeid of a fn item's type is now refused, so the first call below must fail.
#![allow(dead_code, unreachable_code)]

fn item<T>() {}

/*@

fn_type item() = unsafe fn();
    req true;
    ens true;

// The fn_type itself still has a typeid.
lem fn_type_has_typeid()
    req true;
    ens typeid(*item) == typeid(*item);
{
}

@*/

fn size_of_pointee<T>(_p: *const T) -> usize
//@ req true;
//@ ens result == std::mem::size_of::<T>();
{
    std::mem::size_of::<T>()
}

fn main() {
    let mut a = None;
    let mut b = None;
    let m = size_of_pointee(&raw const a); //~should_fail
    let n = size_of_pointee(&raw const b);
    //@ assert m == n;
    return;
    a = Some(item::<u8>);
    b = Some(item::<u64>);
}
