// SOUNDNESS. When VeriFast merges a leaked fraction d of a chunk with a normal one, it assumes 0 < d. It used the comparison for integers, which made it 1 <= d:
// too much, next to any other fraction. So every lemma that says a fraction is at most 1 gave a contradiction.
/*@

lem merge(c: i32)
    req [1/2]ghost_cell::<i32>(c, 0) &*& [_]ghost_cell::<i32>(c, 0); // Producing this merges the two.
    ens false; //~should_fail
{
    ghost_cell_fraction_info::<i32>(c);
}

// The other order.
lem merge2(c: i32)
    req [_]ghost_cell::<i32>(c, 0) &*& [1/2]ghost_cell::<i32>(c, 0);
    ens false; //~should_fail
{
    ghost_cell_fraction_info::<i32>(c);
}

// With merge_fractions.
lem merge3(c: i32, c1: i32)
    req [1/2]ghost_cell::<i32>(c, 0) &*& [_]ghost_cell::<i32>(c1, 0) &*& c == c1;
    ens false; //~should_fail
{
    merge_fractions ghost_cell::<i32>(c, _);
    ghost_cell_fraction_info::<i32>(c);
}

// What is true: the leaked fraction is more than 0, so there can be no leaked fraction next to a full one.
lem more_than_half(c: i32)
    req [1/2]ghost_cell::<i32>(c, 0) &*& [_]ghost_cell::<i32>(c, 0);
    ens [?f]ghost_cell::<i32>(c, 0) &*& 1/2 < f;
{
}

lem next_to_full(c: i32)
    req ghost_cell::<i32>(c, 0) &*& [_]ghost_cell::<i32>(c, 0);
    ens false;
{
    ghost_cell_fraction_info::<i32>(c);
}

@*/

// Without any assumption: this accepted an invalid write.
fn main() {
    //@ let c = create_ghost_cell::<i32>(0);
    //@ leak [1/2]ghost_cell::<i32>(c, 0);
    //@ merge(c);
}
