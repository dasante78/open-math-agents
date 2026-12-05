No final block size rescues (2,2,2,n)
====================================

For every positive integer n, Prop(2,2,2,n) is false. This answers the
large-n part of Lu Liu's Question 22, Oberwolfach, April 28, 2021.
https://web.math.wisc.edu/logic/conf/OW21/talks/Liu.pdf#page=51
The finite-set formulation appears at https://mathoverflow.net/questions/293622 .
The existence of an arbitrary infinite sequence remains open.

Why a calculation on 256 Boolean variables suffices for every n
--------------------------------------------------------------
Take three consecutive two-point blocks, labeled 0 through 5, followed by
an arbitrary positive block T. Label a subset of the first six points by its
six-bit mask, with bit i representing point i. Given a hypothetical valid
coloring c, write F(s) = c(s). For each of the three rows x = 34, 58, 62,
pivot at T with base x and all singleton generators. Both colors occur on
the resulting cube. Hence some Y_x contained in T satisfies
c(x union Y_x) != c(x). Define G_x(s) = c(s union Y_x).

Now form any legal square on the first six points, with base b and two
generators u,v. Its vertices are b, b union u, b union v, b union u union v.
The four F values must include both colors. For each x, three further
four-entry lists must likewise include both colors. Put Y_x in the base,
in generator u, or in generator v; in each case use G_x at vertices containing
the added tail and F at the remaining vertices. These are legal squares
because the tail is disjoint from the first six points and above every one
of them. No disjointness between different Y_x is assumed or needed.

These conditions use only the 64 F values and three independent 64-entry G
tables. All 336 legal squares on the first six points are generated directly.
Each requirement for both colors contributes one positive and one negative
clause. Fix F(empty) by swapping color names. This yields 6,727 clauses.
An independently checked contradiction in this finite relaxation proves
the universal assertion, regardless of the cardinality of T.

Run python3 verify.py (without -O). It regenerates the clauses and checks
each deduction in proof.rup by reverse unit propagation. The solver that
discovered the certificate is unnecessary for verification. A second, independently built proof has passed the Lean 4.33.1 kernel.
PublishedUniversal.lean proves LiuBlocks.no_final_size for every natural n,
with only propext, Classical.choice, and Quot.sound. Compile the supplied
upstream statement, then PublishedUniversal.lean and AuditUniversal.lean,
with the formal-conjectures dependency revision
9097e2f90e66d2f6244209cb1c07f7120d17ec53 on LEAN_PATH.
