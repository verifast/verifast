// On the normal exit of a requires/ensures loop, the loop's `ensures` is assumed with `old_x` meaning the value of `x` at
// the start of the loop. That binding must win over a ghost local the user calls `old_x`; otherwise `ensures` is assumed
// with the wrong value (here `5 <= 1`, false) and the code after the loop is not checked.

void never()
//@ requires false;
//@ ensures true;
{
}

void ghost_named_old()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  //@ int old_x = 5;
  while (x < 1)
  //@ requires 0 <= x &*& x <= 1;
  //@ ensures x == 1 &*& old_x <= 1;
  {
    x = x + 1;
  }
  never(); //~ should_fail
}

void ghost_named_old_after()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  //@ int old_x = 5;
  while (x < 1)
  //@ requires 0 <= x &*& x <= 1;
  //@ ensures x == 1 &*& old_x <= 1;
  {
    x = x + 1;
  }
  // After the loop, `old_x` is the ghost local's (5) again: the loop's `old_x` (0) is for its `ensures` only.
  //@ assert old_x == 5 &*& x == 1;
}
