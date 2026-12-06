pub fn f(x: u32) -> u32 { let c = |a: u32| a + 1; let d = |a: u32| a + 2; let p: fn(u32) -> u32 = d; p(x) }
fn main() { println!("{}", f(0)); }
