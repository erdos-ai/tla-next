---- MODULE Spec ----
F(G(_)) == G(1)
x == F(LAMBDA a : LET IN a)
====
