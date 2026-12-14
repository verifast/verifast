/*@
fn_type generic_step<T>() = unsafe fn(p: *mut T);
    req *p |-> ?v;
    ens *p |-> v;
@*/

unsafe fn noop<T>(p: *mut T)
//@ req *p |-> ?v;
//@ ens *p |-> v;
{}

unsafe fn make_generic_fn_ptr<T>()
//@ req true;
//@ ens [_]is_generic_step::<T>(?f);
{
    //@ produce_fn_ptr_chunk generic_step<T>(noop::<T>)()(p) { call(); }
}
