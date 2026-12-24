// Java: an exception thrown out of a requires/ensures loop leaves it; the loop's `old_x` must not reach the `catch` or the
// enclosing loop. Before, the inner loop's `old_x` hid the outer loop's at its back edge: the false outer `ensures x == old_x`
// was proved and never() looked unreachable (master too).

class MyEx extends Exception {
  MyEx()
  //@ requires true;
  //@ ensures true;
  { super(); }
}

class Test {
  static void never()
  //@ requires false;
  //@ ensures true;
  {}

  static void foo()
  //@ requires true;
  //@ ensures true;
  {
    int x = 0;
    int o = 0;
    while (o < 1)
    //@ requires true;
    //@ ensures x == old_x; //~ should_fail
    {
      try {
        while (true)
        //@ requires true;
        //@ ensures true;
        {
          if (x > 0) throw new MyEx();
          x = x + 1;
        }
      } catch (MyEx e) {
      }
      o = o + 1;
    }
    if (x != 0) never();
  }

  // A REAL local named old_x, and a requires/ensures loop that assigns x: inside the body old_x is a ghost name (the
  // loop's own), so ghost code could assign the real variable, and after the loop it kept the ghost value (VeriFast
  // proved result == 42; run, this returns 0). Such a loop is refused.
  static int real_old()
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
  static int real_old_other_name()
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

  // y is assigned in the loop but has no value at its entry, and an enclosing ghost local is named old_y. The loop's own old_y hides the ghost local everywhere. Before, the false ensures verified and
  // unbound_y_outer_old_y(2) returns 2, not 99.
  static int unbound_y_outer_old_y(int n)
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

  // `requires` may not bind a pattern variable named old_x when the loop assigns x (see ../loop_spec_old_exits.c).
  // Before, `old_x <= 3` was assumed about 5 after the loop, and the false assert verified (master too).
  static void pattern_variable_old()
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
    //@ assert false;
    //@ open pv(_);
  }

  // A pattern variable with another name is fine.
  static void pattern_variable_other_name()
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

  // A ghost local named old_x declared after x must not hide the loop's own old_x where `ensures` is assumed after the
  // loop (see ../loop_spec_old_exits.c). Before, y == 7 was assumed while y == 0 at run time, and never() was reached
  // (master too).
  static void ghost_local_after_x()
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
}

//@ predicate pv(int v) = true;
