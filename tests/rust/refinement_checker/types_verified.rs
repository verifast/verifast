// Restructurings that do not change any type.
pub trait Tr { fn m(&self) -> usize; }
pub struct A { x: usize }
impl Tr for A { fn m(&self) -> usize { self.x } }
impl Drop for A { fn drop(&mut self) {} }
fn g(t: &dyn Tr) -> usize { t.m() }
fn mk(n: usize) -> A { let a = A { x: n }; a }
pub fn tail(n: usize) -> A { let r = mk(n); r }
pub fn late(n: usize) -> usize { let a; { a = mk(n); } g(&a) }
pub fn unsize(n: usize) -> usize { let m = n; let a = A { x: m }; let r = g(&a); r }
pub fn fnptr(x: u32) -> u32 { let c = |a: u32| a + 1; let d = |a: u32| a + 2; let p: fn(u32) -> u32 = c; let r = p(x); r }
pub fn item(n: usize) -> A { let p: fn(usize) -> A = mk; let r = p(n); r }
pub fn bits(x: u32) -> f32 { let r = unsafe { std::mem::transmute::<u32, f32>(x) }; r }
pub fn bytes(n: u32) -> u8 { let s = (n, 0u8); let p = &s as *const (u32, u8) as *const u8; let r = unsafe { *p }; r }
pub fn konst() -> &'static (u8, u8) { let r = &(1, 2); r }
pub fn iter(n: usize) -> impl Iterator<Item = usize> { let r = 0..n; r }
fn main() {}
