A small module with a prolog.
---- MODULE Comments ----
VARIABLE count
\* A line comment about count.
(* left *) Init == count = 0   \* initially zero
           Next == count' = count + 1
(* Inline *) State == (* middle *) count
(* A paragraph with a (* nested comment *) inside
   continues on the second line.

   The next paragraph begins here. *)
Ready == TRUE \* The "first part
\* closes here" in a comment.
====
Text after the module.
Another line of epilog.
