pub trait P { type A; }
pub struct S;
pub fn f() -> usize { impl P for S { type A = u8; } std::mem::size_of::<<S as P>::A>() }
pub fn g<T: P>() -> usize { std::mem::size_of::<T::A>() }
fn main() { println!("{}", g::<S>()); }
