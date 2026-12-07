// Ghost code refers to the self type of an inherent impl as Self, which stands
// for a longer alias applied to the impl's parameters. Errors after Self must
// still be reported at their source columns; self_in_ghost_error_loc.json holds
// the expected location of unknown_name.
pub struct Pair<A, B> {
    a: A,
    b: B,
}

impl<A, B> Pair<A, B> {
    pub fn identity(p: *mut Pair<A, B>) -> *mut Pair<A, B>
    //@ req true;
    //@ ens result == p as *Self &*& p as *Self == p &*& unknown_name == 0;
    {
        p
    }
}

fn main() {}
