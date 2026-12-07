// The type arguments of a generic predicate constructor are inferred from its
// arguments in open and close statements.
/*@

pred_ctor holds<T>(p: *T)() = *p |-> ?v;

pred_ctor holds_any<T>(n: i32)() = true;

lem roundtrip(p: *u16)
    req *p |-> ?v;
    ens *p |-> _;
{
    close holds(p)();
    open holds(p)();
}

// A lifetime parameter is inferred from a reference argument.
pred_ctor borrowed<'a>(r: &'a u8)() = true;

lem lifetime_roundtrip<'b>(r: &'b u8)
    req true;
    ens true;
{
    close borrowed(r)();
    open borrowed(r)();
}

// The arguments are all checked before any is evaluated, so the order of the
// arguments does not affect inference: T is u16, not the type of head(nil).
pred_ctor selected<T>(x: T, p: *T)() = true;

lem order_independent(p: *u16)
    req true;
    ens true;
{
    close selected(head(nil), p)();
    open selected(head(nil), p)();
}

// An integer literal does not fix T before the pointer argument does.
lem literal_first(p: *u16)
    req true;
    ens true;
{
    close selected(1, p)();
    open selected(1, p)();
}

// The same for an expression built from literals.
lem arithmetic_first(p: *u16)
    req true;
    ens true;
{
    close selected(1 + 0, p)();
    open selected(1 + 0, p)();
}

// Both arguments have type T: the literal still does not fix T before x does.
pred_ctor both<T>(a: T, b: T)() = true;

lem literal_and_value(x: u16)
    req true;
    ens true;
{
    close both(1 + 0, x)();
    open both(1 + 0, x)();
}

lem not_inferable()
    req true;
    ens true;
{
    close holds_any(0)(); //~should_fail
    leak holds_any::<u8>(0)();
}

@*/

fn main() {}
