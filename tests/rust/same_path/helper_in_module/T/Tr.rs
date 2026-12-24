pub fn g()
//@ req true;
//@ ens true;
{
    VeriFast_ghost_command();
    let p: *mut i32 = std::ptr::null_mut();
    unsafe { *p = 5; }
}
