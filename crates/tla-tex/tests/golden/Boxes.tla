---- MODULE Boxes ----
VARIABLE x
(***********************************)
(* Each step increases the value.   *)
(* A second line follows.           *)
(***********************************)
Next == /\ x' = x + 1   \*******************
        /\ x  > 0       \* The first line.
                        \* The next line.
                        \*******************
Done == TRUE
====
