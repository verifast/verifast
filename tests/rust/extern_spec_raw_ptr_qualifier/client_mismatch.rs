pub unsafe fn use_mut_wrong_spec<T>(s: raw_ptr_ext::Slot<*mut T>) -> *mut T
//@ req true;
//@ ens true;
{
    s.get_mut() //~should_fail
}
