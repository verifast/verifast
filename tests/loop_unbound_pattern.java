// Java: a local variable that has no value when a loop is entered and that the loop may assign must not be bound by a
// pattern in the body or after the loop (see loop_unbound_pattern.c). Before, each must-fail case below verified
// (master too).

/*@
predicate pv(int v) = true;
@*/

class Test {
  static void never()
  //@ requires false;
  //@ ensures true;
  {}

  // requires/ensures loop, after the loop: x is definitely assigned (javac accepts the read), and x == 5 at run time.
  static void spec_after()
  //@ requires true;
  //@ ensures true;
  {
    int x;
    while (true)
    //@ requires true;
    //@ ensures true;
    {
      x = 5;
      break;
    }
    //@ close pv(7);
    //@ assert pv(x); //~ should_fail
    //@ open pv(_);
    if (x != 7) never();
  }

  // requires/ensures loop, in the body: in the second pass, x == 5 at run time.
  static void spec_body()
  //@ requires true;
  //@ ensures true;
  {
    int x;
    int i = 0;
    while (i < 2)
    //@ requires 0 <= i &*& i <= 2;
    //@ ensures i == 2;
    {
      if (i == 1) {
        //@ close pv(7);
        //@ assert pv(x); //~ should_fail
        //@ open pv(_);
        //@ assert x == 7;
      }
      x = 5;
      i = i + 1;
    }
  }

  // Invariant loop, in the body.
  static void inv_body()
  //@ requires true;
  //@ ensures true;
  {
    int x;
    int i = 0;
    while (i < 2)
    //@ invariant 0 <= i &*& i <= 2;
    {
      if (i == 1) {
        //@ close pv(7);
        //@ assert pv(x); //~ should_fail
        //@ open pv(_);
        //@ assert x == 7;
      }
      x = 5;
      i = i + 1;
    }
  }

  // A later variable of the same name, in a sibling block, is a new variable: a pattern may bind it before it is
  // assigned.
  static void later_variable_same_name()
  //@ requires true;
  //@ ensures true;
  {
    {
      int x;
      int i = 0;
      while (i < 1)
      //@ invariant 0 <= i &*& i <= 1;
      {
        x = 5;
        i = i + 1;
      }
    }
    {
      int x;
      //@ close pv(3);
      //@ assert pv(x);
      //@ open pv(_);
      x = 3;
    }
  }
}
