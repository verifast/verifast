unsafe fn increment_elem(a: &mut [u32; 4], i: usize) -> u32
//@ req (a as *u32)[..4] |-> ?elems &*& 0 <= i &*& i < 4 &*& nth(i, elems) < u32::MAX;
//@ ens (a as *u32)[..4] |-> append(take(i, elems), cons(nth(i, elems) + 1, drop(i + 1, elems))) &*& result == nth(i, elems) + 1;
{
    //@ array_split::<u32>(a as *u32, i);
    //@ drop_n_plus_one(i, elems);
    //@ open array::<u32>((a as *u32) + i, 4 - i, _);
    let v = a[i] + 1;
    a[i] = v;
    //@ close array::<u32>((a as *u32) + i, 4 - i, _);
    //@ array_join::<u32>(a as *u32);
    v
}
