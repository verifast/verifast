pub struct A { x: usize } pub struct B { x: usize }
impl Drop for A { fn drop(&mut self) { println!("A"); } } impl Drop for B { fn drop(&mut self) { println!("B"); } }
pub fn f(n: usize) { let a = B { x: n }; }
fn main() { f(1); }
