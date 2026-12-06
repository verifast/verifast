pub trait Tr { fn m() -> usize; }
impl Tr for fn(u8) -> u8 { fn m() -> usize { 1 } } impl Tr for fn(u16) -> u8 { fn m() -> usize { 2 } }
pub fn g<T: Tr>() -> usize { T::m() }
pub fn f() -> usize { g::<fn(u16) -> u8>() }
fn main() { println!("{}", f()); }
