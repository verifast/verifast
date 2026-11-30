#![allow(dead_code)]
trait Storage { type Value: ?Sized; }
struct Container<T: Storage> { value: T::Value }
struct SliceStorage;
impl Storage for SliceStorage { type Value = [u8]; }
//@ fix Storage::Value_typeid(t: *_) -> *_;

fn pointer_width() -> usize
//@ req true;
//@ ens result == std::mem::size_of::<usize>();
{
    std::mem::size_of::<*const Container<SliceStorage>>()
}
fn main() {}
