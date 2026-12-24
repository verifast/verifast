// A lemma can be called when one of its lifetimes is over: through a lemma pointer chunk that was produced while it was alive. So a lemma's body cannot assume that
// its lifetimes, or those in its type parameters, are alive. With that assumption, `boom` below proved false.
/*@

pred False() = false;

lem dead_absurd<'a>()
    req atomic_mask(MaskTop) &*& [_]lifetime_dead_token('a);
    ens false;
{
    lifetime_token_trade_m(func_lft, 1/2, 'a); //~should_fail
    assert [?q]lifetime_token('a);
    full_borrow_fake_m('a, False);
    open_full_borrow_m(q, 'a, False);
    open False();
}

// The same for the lifetimes in a type.
lem dead_absurd_type<T>()
    req atomic_mask(MaskTop) &*& [_]lifetime_dead_token(lft_of_type::<T>);
    ens false;
{
    lifetime_token_trade_m(func_lft, 1/2, lft_of_type::<T>); //~should_fail
}

// A lemma can require a token instead.
lem with_token<'a>(P: pred())
    req atomic_mask(MaskTop) &*& full_borrow('a, P) &*& [?q]lifetime_token('a);
    ens atomic_mask(MaskTop) &*& full_borrow('a, P) &*& [q]lifetime_token('a);
{
    open_full_borrow_m(q, 'a, P);
    close_full_borrow_m(P);
}

lem_type absurd(k: lifetime_t) = lem();
    req atomic_mask(MaskTop) &*& [_]lifetime_dead_token(k);
    ens false;

pred_ctor Pre(k: lifetime_t)() = [_]lifetime_dead_token(k) &*& is_absurd(_, k);

@*/

unsafe fn boom()
//@ req true;
//@ ens false;
{
    //@ let k = begin_lifetime();
    {
        //@ let_lft 'a = k;
        //@ produce_lem_ptr_chunk absurd(k)() { dead_absurd::<'a>(); };
    }
    //@ end_lifetime(k);
    /*@
    {
        produce_lem_ptr_chunk atomic_block(Pre(k), False)() {
            open Pre(k)();
            assert is_absurd(?l, k);
            l();
        } {
            close Pre(k)();
            perform_atomically();
        }
    }
    @*/
    //@ open False();
}

// A real fn can still assume it: it only runs while its lifetimes are alive.
unsafe fn real_fn<'a>()
//@ req [_]lifetime_dead_token('a);
//@ ens false;
{
    //@ lifetime_token_trade(func_lft, 1/2, 'a);
    //@ assert [?q]lifetime_token('a);
    //@ full_borrow_fake('a, False);
    //@ open_full_borrow(q, 'a, False);
    //@ open False();
}

fn main() {}
