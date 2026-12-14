// Calls of a trait function whose impl uses one of its type parameters more than once in its trait reference.
// Matching the impl's trait reference against the type arguments of the call in g, whose type parameter has the
// same name as the impl's, used to loop forever.

trait Tr {
    fn f() -> i32;
}

struct Pair<A, B> {
    a: A,
    b: B,
}

impl<T> Tr for Pair<T, T> {
    fn f() -> i32 {
        0
    }
}

fn g<T>() -> i32 {
    <Pair<T, T> as Tr>::f()
}

fn h<U>() -> i32 {
    <Pair<U, U> as Tr>::f()
}

fn main() {
    g::<u8>();
    h::<bool>();
}
