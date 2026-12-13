// Send/Sync impls for specific instantiations of a generic ADT, whose generic
// parameter list differs from the ADT's, as in alloc::collections::btree::node.

use std::marker::PhantomData;
use std::ptr::NonNull;

mod marker {
    use std::marker::PhantomData;

    pub enum Owned {}
    pub struct Immut<'a>(PhantomData<&'a ()>);
}

pub struct NodeRef<BorrowType, K, V> {
    node: NonNull<(K, V)>,
    _marker: PhantomData<(BorrowType, K, V)>,
}

unsafe impl<BorrowType, K: Sync, V: Sync> Sync for NodeRef<BorrowType, K, V> {}

unsafe impl<K: Sync, V: Sync> Send for NodeRef<marker::Immut<'_>, K, V> {}
unsafe impl<K: Send, V: Send> Send for NodeRef<marker::Owned, K, V> {}

fn main() {}
