use std::mem::MaybeUninit;
#[repr(C)] pub struct A { r: usize, a: u8, b: u32 }
pub struct B { r: usize, a: u8, b: u32 }
pub fn f(n: usize) -> [MaybeUninit<u8>; 16] { let k = n; unsafe { std::mem::transmute::<B, [MaybeUninit<u8>; 16]>(B { r: k, a: 1, b: 2 }) } }
fn main() { println!("{}", unsafe { f(7)[8].assume_init() }); }
