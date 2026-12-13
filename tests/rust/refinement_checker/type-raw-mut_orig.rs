pub trait Tr { fn m() -> usize; }
impl Tr for *const u8 { fn m() -> usize { 1 } } impl Tr for *mut u8 { fn m() -> usize { 2 } }
pub fn g<T: Tr>() -> usize { T::m() }
pub fn f() -> usize { g::<*const u8>() }
fn main() { println!("{}", f()); }
