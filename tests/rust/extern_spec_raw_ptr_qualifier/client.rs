pub unsafe fn use_mut<T>(s: raw_ptr_ext::Slot<*mut T>) -> *mut T
//@ req true;
//@ ens true;
{
    s.get_mut()
}

pub unsafe fn use_const<T>(s: raw_ptr_ext::Slot<*const T>) -> *const T
//@ req true;
//@ ens true;
{
    s.get_const()
}

pub unsafe fn use_nested<T>(s: raw_ptr_ext::Slot<*mut *const T>) -> *mut *const T
//@ req true;
//@ ens true;
{
    s.get_nested()
}

pub unsafe fn use_pair<A, B>(p: raw_ptr_ext::Pair<*mut A, *const B>) -> *mut A
//@ req true;
//@ ens true;
{
    p.first()
}

pub unsafe fn use_sub<T>(s: raw_ptr_ext::sub::Inner<*mut T>) -> *mut T
//@ req true;
//@ ens true;
{
    s.get()
}
