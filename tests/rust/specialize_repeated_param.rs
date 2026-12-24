// Resolving a trait call to the impl's spec, where the impl's header uses a type parameter twice.

trait Same<B> {
    unsafe fn same(self, other: B) -> bool;
}

struct W<T> { p: *mut T }

impl<T> Same<W<T>> for W<T> {
    unsafe fn same(self, other: W<T>) -> bool
    //@ req true;
    //@ ens result == true;
    {
        true
    }
}

// The caller's type parameter has the same name as the impl's. (This did not terminate.)
unsafe fn same_name<T>(a: W<T>, b: W<T>) -> bool
//@ req true;
//@ ens result == true;
{
    unsafe { a.same(b) }
}

unsafe fn other_name<U>(a: W<U>, b: W<U>) -> bool
//@ req true;
//@ ens result == true;
{
    unsafe { a.same(b) }
}

// The impl above does not apply to W<U> and W<V>, so its spec must not be used.
// (It was: U, to which the impl's T was bound, was matched with V as if it were a parameter of the impl.)
unsafe fn different_types<U, V>(a: W<U>, b: W<V>) -> bool
where W<U>: Same<W<V>>
//@ req true;
//@ ens result == true;
{
    unsafe { a.same(b) } //~should_fail
}

// The same, with no arguments whose types could show the mistake. (This was accepted, and was unsound: at U = u16, V = u8
// the call is to the second impl below and returns false.)
trait Tag<B> {
    unsafe fn tag() -> bool;
}

impl<T> Tag<W<T>> for W<T> {
    unsafe fn tag() -> bool
    //@ req true;
    //@ ens result == true;
    {
        true
    }
}

impl Tag<W<u8>> for W<u16> {
    unsafe fn tag() -> bool
    //@ req true;
    //@ ens result == false;
    {
        false
    }
}

unsafe fn tag_different_types<U, V>() -> bool
where W<U>: Tag<W<V>>
//@ req true;
//@ ens result == true;
{
    unsafe { <W<U> as Tag<W<V>>>::tag() } //~should_fail
}

fn main() {}
