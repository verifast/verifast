// Restructurings that do not change any type.
pub trait Tr { fn m(&self) -> usize; }
pub struct A { x: usize }
impl Tr for A { fn m(&self) -> usize { self.x } }
impl Drop for A { fn drop(&mut self) {} }
fn g(t: &dyn Tr) -> usize { t.m() }
fn mk(n: usize) -> A { A { x: n } }
pub fn tail(n: usize) -> A { mk(n) }
pub fn late(n: usize) -> usize { let a = mk(n); g(&a) }
pub fn unsize(n: usize) -> usize { let a = A { x: n }; g(&a) }
pub fn fnptr(x: u32) -> u32 { let c = |a: u32| a + 1; let d = |a: u32| a + 2; let p: fn(u32) -> u32 = c; p(x) }
pub fn item(n: usize) -> A { let p: fn(usize) -> A = mk; p(n) }
pub fn bits(x: u32) -> f32 { unsafe { std::mem::transmute::<u32, f32>(x) } }
pub fn bytes(n: u32) -> u8 { let s = (n, 0u8); let p = &s as *const (u32, u8) as *const u8; unsafe { *p } }
pub fn konst() -> &'static (u8, u8) { &(1, 2) }
pub fn iter(n: usize) -> impl Iterator<Item = usize> { 0..n }
fn main() {}
