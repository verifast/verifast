#![allow(dead_code)]
trait Storage { type Value: Sized; }
struct Container<T: Storage> { value: T::Value }
//@ fix Storage::Value_typeid(t: *_) -> *_;

fn pointer_width<T: Storage>() -> usize
//@ req true;
//@ ens result == std::mem::size_of::<*const Container<T>>();
{
    std::mem::size_of::<*const Container<T>>()
}
fn main() {}
