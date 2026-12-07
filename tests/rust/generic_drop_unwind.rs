pub fn drop_one_immut<T>(_x: T)
//@ req thread_token(currentThread) &*& <T>.own(currentThread, _x);
//@ ens thread_token(currentThread);
//@ on_unwind_ens thread_token(currentThread);
{}

pub fn drop_one_mut<T>(mut _x: T)
//@ req thread_token(currentThread) &*& <T>.own(currentThread, _x);
//@ ens thread_token(currentThread);
//@ on_unwind_ens thread_token(currentThread);
{}

pub fn drop_two_immut<T, U>(_a: T, _b: U)
//@ req thread_token(currentThread) &*& <T>.own(currentThread, _a) &*& <U>.own(currentThread, _b);
//@ ens thread_token(currentThread);
//@ on_unwind_ens thread_token(currentThread);
{}

pub fn drop_two_mut<T, U>(mut _a: T, mut _b: U)
//@ req thread_token(currentThread) &*& <T>.own(currentThread, _a) &*& <U>.own(currentThread, _b);
//@ ens thread_token(currentThread);
//@ on_unwind_ens thread_token(currentThread);
{}

pub unsafe fn drop_unsound_no_unwind<T>(_x: T)
//@ req thread_token(currentThread) &*& <T>.own(currentThread, _x);
//@ ens thread_token(currentThread);
//@ on_unwind_ens false; //~should_fail
{}
