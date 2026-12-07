struct Wrapper<T: ?Sized> {
    head: u8,
    tail: T,
}

struct SliceDst {
    head: u8,
    tail: [u8],
}

unsafe fn thin_const_u8(a: *const u8, b: *const u8) -> bool
//@ req a == b;
//@ ens result == false;
{ a < b }

unsafe fn thin_mut_u8(a: *mut u8, b: *mut u8) -> bool
//@ req a == b;
//@ ens result == true;
{ a <= b }

unsafe fn thin_generic<T>(a: *const T, b: *const T) -> bool
//@ req a == b;
//@ ens result == false;
{ a > b }

unsafe fn thin_wrapper(a: *const Wrapper<u32>, b: *const Wrapper<u32>) -> bool
//@ req a == b;
//@ ens result == true;
{ a >= b }

unsafe fn wide_eq<T: ?Sized>(a: *const T, b: *const T) -> bool
//@ req a == b;
//@ ens result == true;
{ a == b }

unsafe fn slice_lt(a: *const [u8], b: *const [u8]) -> bool
//@ req (a as *u8) == (b as *u8);
//@ ens result == false;
{ a < b } //~should_fail

unsafe fn slice_mut_le(a: *mut [u8], b: *mut [u8]) -> bool
//@ req (a as *u8) == (b as *u8);
//@ ens result == true;
{ a <= b } //~should_fail

unsafe fn str_gt(a: *const str, b: *const str) -> bool
//@ req (a as *u8) == (b as *u8);
//@ ens result == false;
{ a > b } //~should_fail

unsafe fn generic_unsized_ge<T: ?Sized>(a: *const T, b: *const T) -> bool
//@ req (a as *u8) == (b as *u8);
//@ ens result == true;
{ a >= b } //~should_fail

unsafe fn dst_struct_lt(a: *const SliceDst, b: *const SliceDst) -> bool
//@ req (a as *u8) == (b as *u8);
//@ ens result == false;
{ a < b } //~should_fail

unsafe fn generic_dst_wrapper_lt<T: ?Sized>(a: *const Wrapper<T>, b: *const Wrapper<T>) -> bool
//@ req (a as *u8) == (b as *u8);
//@ ens result == false;
{ a < b } //~should_fail

unsafe fn ghost_wide_le(a: *const [u8], b: *const [u8])
//@ req (a as *u8) == (b as *u8);
//@ ens true;
{
    //@ assert a <= b; //~should_fail
}
