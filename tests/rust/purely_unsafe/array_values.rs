// Opening the points-to chunk of a struct with an array field produces an array chunk whose
// elements are Array_elems of the field's value, and closing it again gives Array_of_elems of the
// array chunk's elements, as in the lemmas Array_to_array and array_to_Array in prelude_core.rsspec.

pub struct Buf {
    data: [u8; 2],
    len: u8,
}

unsafe fn open_close(p: *mut Buf)
//@ req *p |-> ?b;
//@ ens *p |-> Buf { data: Array_of_elems(Array_elems(b.data)), len: b.len };
{
    //@ open_points_to(p);
    //@ close_points_to(p);
}

unsafe fn open_close_same(p: *mut Buf)
//@ req *p |-> ?b;
//@ ens *p |-> b;
{
    //@ open_points_to(p);
    //@ close_points_to(p);
}

fn main() {}
