// As unsafe_cell.rs; not a module but a type, whose associated items have paths that start with `core::`.

#![allow(dead_code, non_camel_case_types)]

pub enum core { A } //~should_fail

impl core {
    pub fn hint() {}
}

fn main() {}
