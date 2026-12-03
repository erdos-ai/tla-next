---- MODULE CSteps ----
EXTENDS Naturals, Sequences, TLC
(* --algorithm CSteps {
variables x = 0, y = TRUE;
{ a: while (x < 3) {
       x := x + 1;
       if (y) { y := FALSE } else { y := TRUE };
     };
  b: either { x := 0 } or { await y; x := 1 };
  c: with (v \in 1..2) { print v; x := v };
     assert x > 0;
}
} *)
\* BEGIN TRANSLATION (chksum(pcal) = "74e305f2" /\ chksum(tla) = "64528ac8")
VARIABLES pc, x, y

vars == << pc, x, y >>

Init == (* Global variables *)
        /\ x = 0
        /\ y = TRUE
        /\ pc = "a"

a == /\ pc = "a"
     /\ IF x < 3
           THEN /\ x' = x + 1
                /\ IF y
                      THEN /\ y' = FALSE
                      ELSE /\ y' = TRUE
                /\ pc' = "a"
           ELSE /\ pc' = "b"
                /\ UNCHANGED << x, y >>

b == /\ pc = "b"
     /\ \/ /\ x' = 0
        \/ /\ y
           /\ x' = 1
     /\ pc' = "c"
     /\ y' = y

c == /\ pc = "c"
     /\ \E v \in 1..2:
          /\ PrintT(v)
          /\ x' = v
     /\ Assert(x' > 0, "Failure of assertion at line 11, column 6.")
     /\ pc' = "Done"
     /\ y' = y

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == a \/ b \/ c
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION 
====
