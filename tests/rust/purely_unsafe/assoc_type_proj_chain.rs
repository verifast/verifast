pub struct Wrap<A>(pub A);
pub struct PairWrap<A, B>(pub A, pub B);

pub trait MyIter {
    type Item;
}

impl<A: MyIter> MyIter for Wrap<A> {
    type Item = <A as MyIter>::Item;
}

impl<A: MyIter, B: MyIter> MyIter for PairWrap<A, B> {
    type Item = (<A as MyIter>::Item, <B as MyIter>::Item);
}

/*@
lem check_assoc_chain<A, B>(x: <PairWrap<Wrap<A>, B> as MyIter>::Item) -> (<A as MyIter>::Item, <B as MyIter>::Item)
    req true;
    ens result == x;
{
    return x;
}

lem check_assoc_chain_reverse<A, B>(x: (<A as MyIter>::Item, <B as MyIter>::Item)) -> <PairWrap<Wrap<A>, B> as MyIter>::Item
    req true;
    ens result == x;
{
    return x;
}
@*/

fn dummy()
//@ req true;
//@ ens true;
{}
