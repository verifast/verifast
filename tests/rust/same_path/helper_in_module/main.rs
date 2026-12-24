// The preprocessor appends its helper fns to the file of the module T::Tr too, so its helper VeriFast_ghost_command is
// T::Tr::VeriFast_ghost_command, as is the fn VeriFast_ghost_command of the trait Tr in the block of the const T. The
// call of the helper in T/Tr.rs got the trait fn's contract (`ens false`), and the null pointer write after it was not checked.
#![allow(dead_code)]
#![allow(non_snake_case)]
#![allow(non_upper_case_globals)]
mod T {
    pub mod Tr;
}

const T: () = {
    trait Tr {
        unsafe fn VeriFast_ghost_command(); //~should_fail
        //@ req true;
        //@ ens false;
    }
    ()
};

fn main() {
    T::Tr::g();
}
