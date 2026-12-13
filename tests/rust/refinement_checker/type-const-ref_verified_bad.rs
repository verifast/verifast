pub trait Tr { fn m(&self) -> usize; }
pub struct A(u8); pub struct B(u8);
impl Tr for A { fn m(&self) -> usize { 1 } } impl Tr for B { fn m(&self) -> usize { 2 } }
pub fn f() -> &'static dyn Tr { &B(7) }
fn main() { println!("{}", f().m()); }
