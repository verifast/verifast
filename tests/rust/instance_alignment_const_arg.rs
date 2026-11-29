// An instance whose type arguments VeriFast cannot translate, here because of a
// char const argument, gets no alignment fact instead of stopping VeriFast. The
// function that mentions it has no contract and is skipped.
pub struct Tag<const C: char> {
    x: u8,
}

pub struct Wrap<T> {
    v: T,
}

pub fn unannotated(_p: *mut Wrap<Tag<'x'>>) {}

pub fn annotated()
//@ req true;
//@ ens true;
{
}

fn main() {}
