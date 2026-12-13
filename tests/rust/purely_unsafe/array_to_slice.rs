// Unsizing coercions from pointers/references to arrays to pointers/references to slices,
// and `<[T]>::as_mut_ptr`.

unsafe fn const_ptr_to_slice(p: *const [u8; 4]) -> *const [u8]
//@ req true;
//@ ens result as *u8 == p as *u8 &*& result.len() == 4;
{
    p as *const [u8]
}

unsafe fn mut_ptr_to_slice(p: *mut [u16; 3]) -> *mut [u16]
//@ req true;
//@ ens result as *u16 == p as *u16 &*& result.len() == 3;
{
    p as *mut [u16]
}

unsafe fn ref_to_slice(a: &[u8; 4]) -> &[u8]
//@ req [_]frac_borrow(?k, ref_initialized_(a)) &*& [?q]lifetime_token(k);
//@ ens [q]lifetime_token(k) &*& result as *u8 == a as *u8 &*& result.len() == 4;
{
    a
}

unsafe fn slice_as_mut_ptr(s: &mut [u8]) -> *mut u8
//@ req true;
//@ ens result == s as *u8;
{
    s.as_mut_ptr()
}
