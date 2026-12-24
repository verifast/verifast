// As helper_in_module, with an inherent fn VeriFast_ghost_command of a struct Tr in the block of the const T. It is verified (it
// does not return), but the call of the helper in T/Tr.rs got its contract (`ens false`).
#![allow(dead_code)]
#![allow(non_snake_case)]
#![allow(non_upper_case_globals)]
mod T {
    pub mod Tr;
}

const T: () = {
    struct Tr;
    impl Tr {
        fn VeriFast_ghost_command() //~should_fail
        //@ req true;
        //@ ens false;
        {
            loop {
                //@ inv true;
            }
        }
    }
    ()
};

fn main() {
    T::Tr::g();
}
