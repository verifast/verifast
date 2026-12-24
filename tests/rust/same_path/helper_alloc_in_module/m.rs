use std::alloc::{Layout, alloc, handle_alloc_error, dealloc};

pub unsafe fn roundtrip()
//@ req true;
//@ ens true;
{
    let p = alloc(Layout::new::<u8>()) as *mut u8;
    if p.is_null() {
        handle_alloc_error(Layout::new::<u8>());
    }
    *p = 5;
    dealloc(p as *mut u8, Layout::new::<u8>());
}
