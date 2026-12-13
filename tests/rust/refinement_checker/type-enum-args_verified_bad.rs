pub trait Tr { fn m(&self) -> usize; }
impl Tr for Option<u8> { fn m(&self) -> usize { 1 } } impl Tr for Option<u16> { fn m(&self) -> usize { 2 } }
pub fn g(t: &dyn Tr) -> usize { t.m() }
pub fn f() -> usize { let a = None::<u16>; g(&a) }
fn main() { println!("{}", f()); }
