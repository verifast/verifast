#[repr(C)] pub struct A { r: usize, a: u8, b: u32 }
pub struct B { r: usize, a: u8, b: u32 }
pub fn f(n: usize) -> u8 { let s = A { r: n, a: 1, b: 2 }; let p = &s as *const A as *const u8; unsafe { *p.add(8) } }
fn main() { println!("{}", f(7)); }
