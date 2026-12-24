// As unsafe_cell.rs; this crate is given the name core.

#![allow(dead_code)]

extern crate self as core; //~should_fail

pub mod cell {
    pub struct UnsafeCell<T> { pub v: T }
}

fn main() {}
