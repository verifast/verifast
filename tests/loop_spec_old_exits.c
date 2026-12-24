// A requires/ensures loop's `old_x` must not be seen outside it. At the back edge, the next pass's `requires` is checked with
// the names it was written with: a ghost local `old_x`, or an enclosing loop's `old_x`, not this loop's (x at the start
// of the pass). Before, both programs below verified, and never() (requires false) was reached at run time. Master accepts
// both.

void never()
//@ requires false;
//@ ensures true;
{
}

// Ghost local old_x = 0: the requires says x <= 1, false from the third pass on.
void ghost_local()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  //@ int old_x = 0;
  while (x < 10)
  //@ requires x <= old_x + 1; //~ should_fail
  //@ ensures true;
  {
    if (x == 2) never();
    x = x + 1;
  }
}

// No ghost local: the inner loop's requires names the OUTER loop's old_x (0).
void outer_old()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  int o = 0;
  while (o < 1)
  //@ requires 0 <= o &*& o <= 1 &*& x == 0;
  //@ ensures true;
  {
    while (x < 10)
    //@ requires x <= old_x + 1; //~ should_fail
    //@ ensures true;
    {
      if (x == 2) never();
      x = x + 1;
    }
    o = o + 1;
  }
}

// The body may not assign the loop's `old_x` or a pattern variable of `requires`: inside the loop they name the values at
// the start of the pass. Such a loop is refused. Before, the assignment below made the false `ensures x == old_x` provable
// (each pass adds 1 to x), and never() was reached at run time (master too).
void assign_old()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  while (x < 10) //~ should_fail
  //@ requires true;
  //@ ensures x == old_x;
  {
    x = x + 1;
    //@ old_x = x;
  }
}

//@ predicate pv(int v) = true;

void assign_pattern_variable()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  //@ close pv(0);
  while (x < 10) //~ should_fail
  //@ requires pv(?v) &*& v == x;
  //@ ensures pv(v) &*& x == v;
  {
    x = x + 1;
    //@ open pv(_);
    //@ close pv(x);
    //@ v = x;
  }
  //@ open pv(_);
}

// A ghost local named old_x that the body assigns. Inside the loop the name
// is the loop's own, so the assignment is refused. Before, an assignment added a binding in front of the environment,
// and removing the first binding named old_x removed the assignment's and left the loop's own: a false assert after
// the loop, or a false requires at the back edge, verified.
void ghost_local_assigned_exit()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  //@ int old_x = 100;
  while (x < 2) //~ should_fail
  //@ requires 0 <= x &*& x <= 2;
  //@ ensures true;
  {
    x = x + 1;
    //@ old_x = 100;
  }
  //@ assert old_x == x;
}

void ghost_local_assigned_back_edge()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  //@ int old_x = -1;
  while (x < 10) //~ should_fail
  //@ requires old_x == x - 1;
  //@ ensures true;
  {
    x = x + 1;
    //@ old_x = 1000;
  }
}

// `old_x = old_x;` reads the loop's own old_x (x at the start of the pass) and wrote the enclosing ghost local, which at
// run time stays -1: the back-edge requires and the final assert verified though both are false.
void c_read_own_write_local()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  //@ int old_x = -1;
  while (x < 2) //~ should_fail
  //@ requires 0 <= x && x <= 2 && (x == 0 || old_x == x - 1);
  //@ ensures true;
  {
    x = x + 1;
    //@ old_x = old_x;
  }
  //@ assert old_x == 1;
}

// A REAL local named old_x, and a requires/ensures loop that assigns x: inside the body old_x is a ghost name (the loop's
// own), so ghost code could assign the real variable, and after the loop it kept the ghost value (VeriFast proved
// result == 42; compiled and run, this returns 0). Such a loop is refused.
int real_old_x_written_by_ghost()
//@ requires true;
//@ ensures result == 42;
{
  int old_x = 0;
  int x = 0;
  while (x < 1) //~ should_fail
  //@ requires x <= 1 &*& (x == 0 || old_x == 42);
  //@ ensures x == 1;
  {
    x = x + 1;
    //@ old_x = 42;
  }
  return old_x;
}

// A real local old_y is fine when the loop does not assign y.
int real_old_other_name()
//@ requires true;
//@ ensures result == 0;
{
  int old_y = 0;
  int x = 0;
  while (x < 1)
  //@ requires x <= 1;
  //@ ensures x == 1;
  {
    x = x + 1;
  }
  return old_y;
}

// y is assigned in the loop but has no value at its entry, and an enclosing ghost local is named old_y. The loop's own old_y (a fresh value where y has none) hides the ghost local at the end of the pass, at
// the back edge and on the exit. Before, the ghost local (7) was read at the end of the pass and on the exit, but y's value
// in the hypothesis made at the back edge: the false ensures verified, and unbound_y_outer_old_y(2) returns 2, not 99.
int unbound_y_outer_old_y(int n)
//@ requires 1 <= n &*& n <= 1000;
//@ ensures result == 99;
{
  //@ int old_y = 7;
  int x = 0;
  int y;
  while (x < n)
  //@ requires 0 <= x &*& x <= n;
  //@ ensures (old_y != 7 || old_x >= n || x == 99) && (old_y == 7 || x == 99); //~ should_fail
  {
    y = 5;
    x = x + 1;
  }
  return x;
}

// Control: the same with y initialized, so the loop has its own old_y (y's value): refused the same way, before and now.
int init_y_outer_old_y(int n)
//@ requires 1 <= n &*& n <= 1000;
//@ ensures result == 99;
{
  //@ int old_y = 7;
  int x = 0;
  int y = 0;
  while (x < n)
  //@ requires 0 <= x &*& x <= n;
  //@ ensures (old_y != 7 || old_x >= n || x == 99) && (old_y == 7 || x == 99); //~ should_fail
  {
    y = 5;
    x = x + 1;
  }
  return x;
}

// The same shape with a true ensures verifies: no refusal for a variable with no value at the entry.
int unbound_y_outer_old_y_holds(int n)
//@ requires 1 <= n &*& n <= 1000;
//@ ensures result == n;
{
  //@ int old_y = 7;
  int x = 0;
  int y;
  while (x < n)
  //@ requires 0 <= x &*& x <= n;
  //@ ensures x == n;
  {
    y = 5;
    x = x + 1;
  }
  //@ assert old_y == 7;
  return x;
}

// The body assigns `old_x` inside a C11 `_Generic`, where a check for assignments would not see it. The assignment's
// binding stays in front (the loop's own bindings are removed by position), so at the back edge the next pass's `requires`
// reads `old_x` as the body left it (1000): `old_x == x - 1` is false. Before, the back edge removed the assignment's
// binding by name, left the loop's own `old_x` (x at the start of the pass) in front, the false `requires` was accepted,
// and never() was reached at run time.
void generic_assign_back_edge()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  //@ int old_x = -1;
  while (x < 10)
  //@ requires old_x == x - 1; //~ should_fail
  //@ ensures true;
  {
    if (x == 5) never();
    x = x + 1;
    //@ int dummy = _Generic(0, int: (old_x = 1000));
  }
}

// Nested requires/ensures loops: the inner loop assigns `x` (here without changing it), so it has its own `old_x`. After
// the inner loop that binding is gone: at the outer loop's back edge, `old_x` in the outer `ensures` is x at the start of
// the OUTER pass. The outer pass adds 1 to x, so its `ensures x == old_x` is false.
void nested_inner_old_outlives(int n)
//@ requires 0 <= n &*& n <= 100;
//@ ensures true;
{
  int x = 0;
  int o = 0;
  while (o < n)
  //@ requires o <= n &*& 0 <= x &*& x <= o;
  //@ ensures x == old_x; //~ should_fail
  {
    x = x + 1;
    int j = 0;
    while (j < 1)
    //@ requires 0 <= j &*& j <= 1;
    //@ ensures x == old_x;
    {
      x = x + 0;
      j = j + 1;
    }
    o = o + 1;
  }
  if (x != 0) never();
}

// The same shape where the outer `ensures` does hold: each pass leaves x as it found it.
void nested_inner_old_ok(int n)
//@ requires 0 <= n &*& n <= 100;
//@ ensures true;
{
  int x = 0;
  int o = 0;
  while (o < n)
  //@ requires o <= n;
  //@ ensures x == old_x;
  {
    int j = 0;
    while (j < 1)
    //@ requires 0 <= j &*& j <= 1;
    //@ ensures x == old_x;
    {
      x = x + 0;
      j = j + 1;
    }
    o = o + 1;
  }
  //@ assert x == 0;
}

// After the loop, the loop's `old_x` cannot be named.
void old_after_loop()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  while (x < 10)
  //@ requires x <= 10;
  //@ ensures x == 10 &*& old_x <= 10;
  {
    x = x + 1;
  }
  //@ assert old_x == 0; //~ should_fail
}

// `requires` may not bind a pattern variable named old_x when the loop assigns x: in `ensures`, old_x would mean the
// loop's own old_x where it is checked (at the end of the pass) but the pattern variable's value (here 5) where it is
// assumed (after the loop). Such a pattern variable is refused. Before, `old_x <= 3` was assumed about 5 and never()
// was reached at run time (master too).
void pattern_variable_old()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  //@ close pv(5);
  while (x < 3)
  //@ requires pv(?old_x) &*& 0 <= x &*& x <= 3; //~ should_fail
  //@ ensures pv(_) &*& x == 3 &*& old_x <= 3;
  {
    x = x + 1;
  }
  never();
  //@ open pv(_);
}

// A pattern variable with another name is fine.
void pattern_variable_other_name()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  //@ close pv(5);
  while (x < 3)
  //@ requires pv(?v) &*& 0 <= x &*& x <= 3;
  //@ ensures pv(v) &*& x == 3 &*& old_x <= 3;
  {
    x = x + 1;
  }
  //@ open pv(_);
}

// A binding named old_x made after x (here a ghost local) must not hide the loop's own old_x where `ensures` is assumed
// after the loop: `ensures` is checked with the loop's own old_x (x at the start of the pass, at most 3), so it must be
// assumed with it too. Before, `old_x <= 3 || y == 7` was assumed about the ghost local (100), so y == 7 was assumed while
// y == 0 at run time, and never() was reached (master too).
void ghost_local_after_x()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  int y = 0;
  //@ int old_x = 100;
  while (x < 3)
  //@ requires 0 <= x &*& x <= 3;
  //@ ensures old_x <= 3 || y == 7;
  {
    x = x + 1;
    y = y;
  }
  if (y != 7) never(); //~ should_fail
}

// The same with old_x bound by `open` after x.
void open_pattern_after_x()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  int y = 0;
  //@ close pv(100);
  //@ open pv(?old_x);
  while (x < 3)
  //@ requires 0 <= x &*& x <= 3;
  //@ ensures old_x <= 3 || y == 7;
  {
    x = x + 1;
    y = y;
  }
  if (y != 7) never(); //~ should_fail
}

// The same with old_x bound by an earlier loop's `ensures` (its pattern variables stay in scope after it).
void earlier_loop_ensures_pattern()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  int y = 0;
  int i = 0;
  //@ close pv(100);
  while (i < 1)
  //@ requires pv(100) &*& 0 <= i &*& i <= 1;
  //@ ensures pv(?old_x) &*& old_x == 100 &*& i == 1;
  {
    i = i + 1;
  }
  while (x < 3)
  //@ requires 0 <= x &*& x <= 3;
  //@ ensures old_x <= 3 || y == 7;
  {
    x = x + 1;
    y = y;
  }
  //@ open pv(_);
  if (y != 7) never(); //~ should_fail
}

// After the loop, the ghost local named old_x is the one seen again, and the loop's `ensures` was assumed with the loop's
// own old_x: both facts hold together.
void ghost_local_after_x_ok()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  //@ int old_x = 100;
  while (x < 3)
  //@ requires 0 <= x &*& x <= 3;
  //@ ensures x == 3 &*& old_x <= 3;
  {
    x = x + 1;
  }
  //@ assert x == 3 &*& old_x == 100;
}
