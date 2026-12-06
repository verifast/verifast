pub trait Tr { fn m(&self) -> usize; }
pub struct A { x: usize }
pub struct B { x: usize }
impl Tr for A { fn m(&self) -> usize { self.x } }
impl Tr for B { fn m(&self) -> usize { self.x + 1 } }
pub fn g(t: &dyn Tr) -> usize { t.m() }
pub fn f(n: usize) -> usize { let a = A { x: n }; let b = B { x: n }; g(&a) }
fn main() { println!("{}", f(1)); }
