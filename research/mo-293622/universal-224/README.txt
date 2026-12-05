No positive final block rescues the prefix (2,2,4)
=================================================

With initial blocks of sizes (2,2,4) and an arbitrary positive last block T,
call the eight initial points 0 through 7 in increasing order. A valid coloring
would give a Boolean function F(s) on 8-bit masks by taking the tail empty.
For each of the six rows 70, 82, 122, 126, 222, 226, the pivot at the last
block with that row as base and singleton generators must see both colors.
Choose a witness Y in T of the opposite color and define G(s) by adjoining
this same Y to any row s. This yields one F and six tables G. The choices
for different rows need not be disjoint.

Enumerate each admissible cube on the eight points. Earlier points can be
in the base or omitted. Each pivot point anchors its own generator. Every
later initial point can be in the base, in one of the generators, or omitted.
Each cube must see both colors under F, and separately under each table G
because Y can be placed in the base. It must also see both colors when Y is
placed in any one generator, in which case use G at the vertices that select
that generator and F elsewhere. These restrictions and opposite colors at
the six witness rows are necessary for every size of T. Swap color names
to fix F(0). The resulting 195,565 clauses on 1,792 Boolean variables are
inconsistent. Run python3 verify.py to reconstruct them from this description
and check all 10,496 steps of the supplied reverse unit propagation proof.

Monotonicity in each block then rules out (2,2,3,n) and (2,2,2,n) as well.
The latter also has a separate, smaller proof verified by the Lean kernel.
This exact (2,2,4,n) obstruction is verified here by a Python certificate
checker. It does not settle the infinite-sequence question.
