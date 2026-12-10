use std::ptr::NonNull;

unsafe fn advance_one(p: NonNull<u8>) -> NonNull<u8>
//@ req pointer_within_limits(p.as_ptr() + 1) == true &*& p.as_ptr() + 1 != 0;
//@ ens result.as_ptr() == p.as_ptr() + 1;
{
    p.add(1)
}
