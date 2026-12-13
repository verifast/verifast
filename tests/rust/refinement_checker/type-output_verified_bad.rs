pub struct A { pub x: usize } pub struct B { pub x: usize }
impl A { pub fn m(&self) -> usize { self.x } } impl B { pub fn m(&self) -> usize { self.x + 1 } }
pub fn f(n: usize) -> B { B { x: n } }
fn main() { println!("{}", f(1).m()); }
