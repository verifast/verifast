// A local variable that has no value when a loop is entered (`int x;`) and that the loop may assign is bound, in the
// loop body and after the loop, to a fresh value that stands for "possibly unassigned": at run time it may hold a value
// the loop gave it (in an earlier pass, or before the loop was left). Reading it is refused ("Unbound variable"), as
// before, until it is assigned; and an assertion may not bind it, neither by a pattern, as in `assert pv(x)`, nor by an
// equality, as in `assert true &*& x == 7`. Before, both forms bound it to the matched value, and each must-fail case
// below reached never() at run time (master too). An assertion may still bind a local that has not been assigned yet
// anywhere else, including a later variable of the same name.

//@ predicate pv(int v) = true;

void never();
//@ requires false;
//@ ensures true;

// requires/ensures loop, after the loop: at run time x == 5.
void spec_after()
//@ requires true;
//@ ensures true;
{
  int x;
  int i = 0;
  while (i < 1)
  //@ requires 0 <= i &*& i <= 1;
  //@ ensures i == 1;
  {
    x = 5;
    i = i + 1;
  }
  //@ close pv(7);
  //@ assert pv(x); //~ should_fail
  //@ open pv(_);
  if (x != 7) never();
}

// requires/ensures loop, in the body: in the second pass, x == 5 at run time.
void spec_body()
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
      if (x != 7) never();
    }
    x = 5;
    i = i + 1;
  }
}

// Invariant loop, after the loop.
void inv_after()
//@ requires true;
//@ ensures true;
{
  int x;
  int i = 0;
  while (i < 1)
  //@ invariant 0 <= i &*& i <= 1;
  {
    x = 5;
    i = i + 1;
  }
  //@ close pv(7);
  //@ assert pv(x); //~ should_fail
  //@ open pv(_);
  if (x != 7) never();
}

// Invariant loop, in the body.
void inv_body()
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
      if (x != 7) never();
    }
    x = 5;
    i = i + 1;
  }
}

// Nested loops: only the inner loop assigns x; the pattern is in the outer loop's body, before the inner loop.
void nested_body()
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
      if (x != 7) never();
    }
    int j = 0;
    while (j < 1)
    //@ requires 0 <= j &*& j <= 1;
    //@ ensures j == 1;
    {
      x = 5;
      j = j + 1;
    }
    i = i + 1;
  }
}

// Nested loops: an invariant loop around a requires/ensures loop that assigns x; the pattern is after both.
void nested_after()
//@ requires true;
//@ ensures true;
{
  int x;
  int i = 0;
  while (i < 1)
  //@ invariant 0 <= i &*& i <= 1;
  {
    int j = 0;
    while (j < 1)
    //@ requires 0 <= j &*& j <= 1;
    //@ ensures j == 1;
    {
      x = 5;
      j = j + 1;
    }
    i = i + 1;
  }
  //@ close pv(7);
  //@ assert pv(x); //~ should_fail
  //@ open pv(_);
  if (x != 7) never();
}

// A loop made with a label, an invariant and goto, in the body.
void goto_body()
//@ requires true;
//@ ensures true;
{
  int x;
  int i = 0;
loop:
  //@ invariant 0 <= i &*& i <= 2;
  if (i == 1) {
    //@ close pv(7);
    //@ assert pv(x); //~ should_fail
    //@ open pv(_);
    if (x != 7) never();
  }
  x = 5;
  i = i + 1;
  if (i < 2) goto loop;
}

// Reading such a variable after the loop is refused, as before.
void read_after()
//@ requires true;
//@ ensures true;
{
  int x;
  int i = 0;
  while (i < 1)
  //@ invariant 0 <= i &*& i <= 1;
  {
    x = 5;
    i = i + 1;
  }
  int y = x; //~ should_fail
}

// Once the variable is assigned (in the body, or after the loop), a pattern matches it as usual.
void assigned_then_matched()
//@ requires true;
//@ ensures true;
{
  int x;
  int i = 0;
  while (i < 2)
  //@ invariant 0 <= i &*& i <= 2;
  {
    x = 5;
    //@ close pv(5);
    //@ assert pv(x);
    //@ open pv(_);
    i = i + 1;
  }
  x = 7;
  //@ close pv(7);
  //@ assert pv(x);
  //@ open pv(_);
}

// A variable declared in the body or after the loop is not affected: a pattern may bind it before it is assigned, as
// outside loops.
void other_variables()
//@ requires true;
//@ ensures true;
{
  int x = 0;
  int i = 0;
  while (i < 1)
  //@ requires 0 <= i &*& i <= 1;
  //@ ensures i == 1;
  {
    int y;
    //@ close pv(3);
    //@ assert pv(y);
    //@ open pv(_);
    y = 3;
    x = y;
    i = i + 1;
  }
  int z;
  //@ close pv(4);
  //@ assert pv(z);
  //@ open pv(_);
  z = 4;
}

// A later variable of the same name, declared once the loop's variable has gone out of scope, is a new variable: a
// pattern may bind it before it is assigned.
void later_variable_same_name()
//@ requires true;
//@ ensures true;
{
  {
    int x;
    int i = 0;
    while (i < 1)
    //@ requires 0 <= i &*& i <= 1;
    //@ ensures i == 1;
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

// A pattern in an assertion of another scope binds a variable of that scope, not the function's variable of the same
// name: closing a precise predicate whose output parameter is named x, with the output left open, binds the
// predicate's x while its body is consumed. This verifies, in the loop body and after the loop.
//@ predicate pq(int *p; int x) = integer(p, x);

void other_scope_same_name(int *p)
//@ requires integer(p, 3);
//@ ensures integer(p, 3);
{
  int x;
  int i = 0;
  while (i < 1)
  //@ requires integer(p, 3) &*& 0 <= i &*& i <= 1;
  //@ ensures integer(p, 3) &*& i == 1;
  {
    //@ close pq(p, _);
    //@ open pq(p, _);
    x = 5;
    i = i + 1;
  }
  //@ close pq(p, _);
  //@ open pq(p, _);
  int j = 0;
  while (j < 1)
  //@ invariant integer(p, 3) &*& 0 <= j &*& j <= 1;
  {
    x = 6;
    j = j + 1;
  }
  //@ close pq(p, _);
  //@ open pq(p, _);
}

// After such an assertion, the function's x still may not be bound by a pattern.
void other_scope_then_own(int *p)
//@ requires integer(p, 3);
//@ ensures integer(p, 3);
{
  int x;
  int i = 0;
  while (i < 1)
  //@ requires 0 <= i &*& i <= 1;
  //@ ensures i == 1;
  {
    x = 5;
    i = i + 1;
  }
  //@ close pq(p, _);
  //@ open pq(p, _);
  //@ close pv(7);
  //@ assert pv(x); //~ should_fail
  //@ open pv(_);
  if (x != 7) never();
}

// An equality that names such a variable, as in `assert true &*& x == 7`, may not bind it either: it is checked
// against the variable's possibly-unassigned value, which is refused. Invariant loop, after the loop.
void eq_inv_after()
//@ requires true;
//@ ensures true;
{
  int x;
  int i = 0;
  while (i < 1)
  //@ invariant 0 <= i &*& i <= 1;
  {
    x = 5;
    i = i + 1;
  }
  //@ assert true &*& x == 7; //~ should_fail
  if (x != 7) never();
}

// requires/ensures loop, after the loop (here x is assigned on every path that leaves the loop, so it is 5).
void eq_spec_after()
//@ requires true;
//@ ensures true;
{
  int x;
  int i = 0;
  while (i < 1)
  //@ requires 0 <= i &*& i <= 1;
  //@ ensures i == 1;
  {
    x = 5;
    i = i + 1;
  }
  //@ assert true &*& x == 7; //~ should_fail
  if (x != 7) never();
}

// Invariant loop, in the body, second pass.
void eq_inv_body()
//@ requires true;
//@ ensures true;
{
  int x;
  int i = 0;
  while (i < 2)
  //@ invariant 0 <= i &*& i <= 2;
  {
    if (i == 1) {
      //@ assert true &*& x == 7; //~ should_fail
      if (x != 7) never();
    }
    x = 5;
    i = i + 1;
  }
}

// A loop made with a label, an invariant and goto, after the loop.
void eq_goto_after()
//@ requires true;
//@ ensures true;
{
  int x;
  int i = 0;
loop:
  //@ invariant 0 <= i &*& i <= 1;
  if (i < 1) {
    x = 5;
    i = i + 1;
    goto loop;
  }
  //@ assert true &*& x == 7; //~ should_fail
  if (x != 7) never();
}

void need7(int v);
//@ requires v == 7;
//@ ensures true;

// Binding x to 7 and then passing it to a function that requires 7.
void eq_then_call()
//@ requires true;
//@ ensures true;
{
  int x;
  int i = 0;
  while (i < 1)
  //@ invariant 0 <= i &*& i <= 1;
  {
    x = 5;
    i = i + 1;
  }
  //@ assert true &*& x == 7; //~ should_fail
  need7(x);
}

// Once the variable is assigned, an equality is checked as usual; without a loop, an equality may still bind a
// variable that has not been assigned yet.
void eq_assigned_and_no_loop()
//@ requires true;
//@ ensures true;
{
  int x;
  int i = 0;
  while (i < 2)
  //@ invariant 0 <= i &*& i <= 2;
  {
    x = 5;
    //@ assert true &*& x == 5;
    i = i + 1;
  }
  x = 7;
  //@ assert true &*& x == 7;
  int y;
  //@ assert true &*& y == 3;
  y = 3;
}

// Reading such a variable after a requires/ensures loop is refused, as before, in an annotation too.
void spec_read_after()
//@ requires true;
//@ ensures true;
{
  int x;
  int i = 0;
  while (true)
  //@ requires 0 <= i &*& i <= 1;
  //@ ensures true;
  {
    if (i >= 1) { x = 5; break; }
    i = i + 1;
  }
  //@ assert x == 5; //~ should_fail
}
