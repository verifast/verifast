// A loop modifies every variable its body assigns, including an assignment nested in an expression the check used to
// skip (here a C11 `_Generic`). Before, such a variable was not treated as modified: it kept its value from before the
// loop, and each must-fail case below verified. (A C struct local whose address is taken lives in memory, so `s.a = ...` on it is a heap
// write, which was always handled; tests/rust/loop_assigned_fields.rs has the ghost struct field case.)

void never()
//@ requires false;
//@ ensures true;
{
}

// A ghost local assigned inside `_Generic`.
void generic_ghost()
//@ requires true;
//@ ensures true;
{
  int i = 0;
  //@ int g = 0;
  while (i < 3)
  //@ invariant 0 <= i &*& i <= 3;
  {
    i = i + 1;
    //@ int d = _Generic(0, int: (g = g + 1));
  }
  //@ assert g == 0; //~ should_fail
}

// A real local assigned inside `_Generic`: never() is reached at run time.
void generic_real()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  int y = 0;
  while (x < 1)
  //@ invariant 0 <= x &*& x <= 1;
  {
    x = x + 1;
    int d = _Generic(0, int: (y = 5));
  }
  if (y != 0) never(); //~ should_fail
}

// The same where the invariant says what the loop does: it verifies.
void generic_real_ok()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  int y = 0;
  while (x < 1)
  //@ invariant 0 <= x &*& x <= 1 &*& y == 5 * x;
  {
    x = x + 1;
    int d = _Generic(0, int: (y = 5));
  }
  //@ assert y == 5;
}
