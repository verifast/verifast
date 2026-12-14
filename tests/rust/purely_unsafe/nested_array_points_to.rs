struct Inner {
    x: i32,
}

struct Outer<T> {
    inner: Inner,
    arr: [T; 2],
    tag: usize,
}

unsafe fn update_nested_inner_x<T>(dst: *mut Outer<T>, new_x: i32)
//@ req *dst |-> ?d;
//@ ens *dst |-> Outer::<T> { inner: Inner { x: new_x }, arr: d.arr, tag: d.tag };
{
    //@ open_points_to(dst);
    (*dst).inner.x = new_x;
    //@ close_points_to(dst);
}

unsafe fn overwrite_array_field<T: Copy>(dst: *mut Outer<T>, new_arr: [T; 2])
//@ req *dst |-> ?d;
//@ ens *dst |-> Outer::<T> { inner: d.inner, arr: new_arr, tag: d.tag };
{
    //@ open_points_to(dst);
    (*dst).arr = new_arr;
    //@ close_points_to(dst);
}

// An array field's points-to chunk is a whole-array chunk; an array chunk for the field's elements is obtained from it
// (Array_to_array), not by auto-closing the array predicate from element chunks.
unsafe fn array_field_elems<T>(dst: *mut Outer<T>)
//@ req *dst |-> ?d;
//@ ens *dst |-> d;
{
    //@ open_points_to(dst);
    //@ assert array::<T>((&(*dst).arr) as *T, 2, ?elems);
    //@ close_points_to(dst);
}
