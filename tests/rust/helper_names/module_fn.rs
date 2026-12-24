// As nested_fn.rs, for a fn `VeriFast_x` of a module.
mod m {
    pub fn VeriFast_x() -> i32 { //~should_fail
        5
    }
}

fn f() -> i32
//@ req true;
//@ ens true;
{
    m::VeriFast_x()
}

fn main() {}
