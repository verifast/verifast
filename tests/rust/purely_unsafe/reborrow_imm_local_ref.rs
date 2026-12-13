// Creating a shared reference to an immutable local whose type does not need dropping is a no-op.
// A shared reborrow of such a reference must be a no-op as well.

pub struct NodeRef<T> {
    node: *mut T,
    height: usize,
}

impl<T> NodeRef<T> {
    unsafe fn as_ptr(this: &Self) -> *mut T
    //@ req [?f](*this |-> ?r);
    //@ ens [f](*this |-> r) &*& result == r.node;
    {
        //@ open_points_to(this);
        let p = this.node;
        //@ close_points_to(this, f);
        p
    }

    unsafe fn into_ptr(self) -> *mut T
    //@ req true;
    //@ ens result == self.node;
    {
        Self::as_ptr(&self)
    }
}

unsafe fn read_u8(p: &u8) -> u8
//@ req [?f](*p |-> ?v);
//@ ens [f](*p |-> v) &*& result == v;
{
    *p
}

unsafe fn read_local() -> u8
//@ req true;
//@ ens result == 42;
{
    let x = 42u8;
    read_u8(&x)
}

unsafe fn read_through_local_ref() -> u8
//@ req true;
//@ ens result == 42;
{
    let x = 42u8;
    let r = &x;
    read_u8(r)
}

fn main() {}
