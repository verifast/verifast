use std::mem::{MaybeUninit, size_of};
use std::ptr::NonNull;

struct Empty {}

struct Node<T> {
    next: Option<NonNull<Node<T>>>,
    elem: T,
}

unsafe fn zst_branch_is_reachable<T>() -> usize
//@ req true;
//@ ens result == std::mem::size_of::<T>();
{
    let mu_sz = size_of::<MaybeUninit<T>>();
    if size_of::<T>() == 0 {
        // Stock VeriFast emitted 0 < sizeof(MaybeUninit<T>), which combined with
        // size_of_MaybeUninit falsely proved 0 < sizeof(T) and made this branch unreachable.
        0
    } else {
        mu_sz
    }
}

unsafe fn empty_struct_can_be_zst() -> bool
//@ req true;
//@ ens true;
{
    if size_of::<Empty>() == 0 {
        true
    } else {
        false
    }
}

unsafe fn non_zst_node_size_is_positive<T>() -> usize
//@ req true;
//@ ens result > 0;
{
    size_of::<Node<T>>()
}
