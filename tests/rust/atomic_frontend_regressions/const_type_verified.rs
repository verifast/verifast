#![allow(dead_code)]
pub fn apply<const RENAMED: bool>(x: u8) -> u8 {
    identity__VeriFast_wrapper(x)
}
fn identity__VeriFast_wrapper(x: u8) -> u8 { x }
fn main() {}
