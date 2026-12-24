// What stays allowed: the program's own predicates, also when the last part of the name is that of a predicate in the spec files.
pub struct S { x: u32 }
/*@
pred <S>.own(t, s) = s.x < 10;
pred mine(x: i32;) = x == 3;
pred abstract_(x: i32);
@*/
mod m {
    //@ pred alloc_block(x: i32;) = x == 4;
    //@ lem f() req true; ens m::alloc_block(4); { close m::alloc_block(4); }
}
fn main() {}
