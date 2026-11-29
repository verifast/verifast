// Ghost code in an inherent impl can refer to the impl's self type as Self.
pub struct Wrap<T> {
    x: T,
}

impl Wrap<u16> {
    pub fn size() -> usize
    //@ req true;
    //@ ens result == std::mem::size_of::<Self>();
    {
        std::mem::size_of::<Wrap<u16>>()
    }
}

impl<T> Wrap<T> {
    pub fn identity(p: *mut Wrap<T>) -> *mut Wrap<T>
    //@ req true;
    //@ ens result == p as *Self;
    {
        p
    }
}

// In a macro, Self is the only way for ghost code to name each expansion's type.
macro_rules! sized {
    ($t:ty) => {
        impl Wrap<$t> {
            pub fn size_of_self() -> usize
            //@ req true;
            //@ ens result == std::mem::size_of::<Self>();
            {
                std::mem::size_of::<Wrap<$t>>()
            }
        }
    };
}

sized!(u8);
sized!(u64);

impl Wrap<u32> {
    pub fn wrong_size() -> usize
    //@ req true;
    //@ ens result == std::mem::size_of::<Self>(); //~should_fail
    {
        std::mem::size_of::<Wrap<u8>>()
    }
}

// Self inside a string literal is not the self type.
impl Wrap<u16> {
    pub fn literal()
    //@ req true;
    //@ ens length("Self") == 4;
    {
    }
}

// Identifiers that contain Self are not rewritten. The ghost lexer accepts $,
// apostrophes and non-ASCII characters in identifiers.
/*@
fix Self$tag() -> i32 { 3 }
fix éSelf() -> i32 { 4 }
fix Self'() -> i32 { 5 }
@*/

impl Wrap<u16> {
    pub fn identifiers()
    //@ req true;
    //@ ens Self$tag() == 3 &*& éSelf() == 4 &*& Self'() == 5;
    {
    }
}

// An impl whose self type ghost code cannot name still verifies when the
// annotations do not use Self.
pub enum Borrowed<'a> {
    Byte(&'a u8),
}

impl<'a> Borrowed<'a> {
    pub fn unused_self()
    //@ req true;
    //@ ens true;
    {
    }
}

// A self type that the translator cannot translate, here because of a char
// const argument, also gets no alias.
pub struct Tag<const C: char> {
    x: u8,
}

impl Tag<'x'> {
    pub fn untranslatable_self()
    //@ req true;
    //@ ens true;
    {
    }
}

// The aliases cannot clash with type names in the source.
pub struct Self__0 {
    x: u64,
}

impl Wrap<i8> {
    pub fn source_name() -> usize
    //@ req true;
    //@ ens result == std::mem::size_of::<Self__0>();
    {
        std::mem::size_of::<Self__0>()
    }
}

fn main() {}
