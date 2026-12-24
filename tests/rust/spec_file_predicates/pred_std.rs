// The same for a predicate that the specs of std declare.
//@ pred std::alloc::alloc_block(ptr: *u8; layout: std::alloc::Layout) = layout == std::alloc::Layout::new::<u32>(); //~should_fail
fn main() {}
