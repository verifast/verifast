// SOUNDNESS. When VeriFast merges a leaked fraction d of a chunk with a normal one, it assumes 0 < d. It used the comparison for integers, which made it 1 <= d.
// See also rust/leaked_fraction_merge.rs.
//@ #include "ghost_cells.gh"

/*@

lemma void merge(int c)
    requires [1/2]ghost_cell<int>(c, 0) &*& [_]ghost_cell<int>(c, 0);
    ensures false; //~should_fail
{
    ghost_cell_fraction_info<int>(c);
}

lemma void more_than_half(int c)
    requires [1/2]ghost_cell<int>(c, 0) &*& [_]ghost_cell<int>(c, 0);
    ensures [?f]ghost_cell<int>(c, 0) &*& 1/2 < f;
{
}

@*/

void exploit()
//@ requires true;
//@ ensures true;
{
    //@ int c = create_ghost_cell<int>(0);
    //@ leak [1/2]ghost_cell<int>(c, 0);
    //@ merge(c);
}
