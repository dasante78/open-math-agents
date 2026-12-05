An explicit negative answer to Liu's Question 4.22
=================================================

Let a be at least 2 and r be positive. If n is at least 2^(r−1), there is a
coloring for the tuple consisting of a followed by r copies of n. Thus no
fixed r rules out every common tail size. In the specific tuple (2,n,n,n),
n=4 already gives a counterexample to the proposed obstruction.

Source: Lu Liu, The combinatorial equivalence of a computability theoretic
question, arXiv:2012.13588, Question 4.22, page 22.
https://arxiv.org/pdf/2012.13588#page=22
Our construction extends the coloring in Liu's Proposition 3.4. The question
also appears in the 2021 Oberwolfach slides, Question 22.

Construction
------------
Choose two distinguished points p,q of the first block. In the following
blocks mark respectively 2^(r−1), 2^(r−2), ..., 2, 1 points. Color a subset
S by the sum modulo two of these two bits:
  1. Whether p and q both belong to S.
  2. The parity of the number of marked points in S.

At the first pivot, restrict attention to the four vertices obtained by
switching the generators starting at p and q. The base and all other
generators avoid p,q. Across the four vertices the first bit is 1 exactly
once. The four parity bits sum to zero modulo two, because the base occurs
four times and each switched generator occurs twice. Consequently the four
colors have odd sum. They cannot all be the same.

At a later pivot, the first bit is fixed. Consider the generators starting
at the marked pivot points. They are disjoint and each meets the pivot block
only at its anchor. None reaches an earlier block. There are strictly fewer
marked points in all the later blocks together than marked pivot points.
Some such generator therefore contains no later marked point. Switching
it changes the parity bit, so this cube contains both colors.

The proof covers any finite number of blocks. The common block size depends
on the requested length, which leaves the infinite-sequence problem open.

Sharp four-block threshold
--------------------------
Combining the construction with the independent unrestricted negative
certificate for (2,3,3,3) shows that (2,n,n,n) has a coloring exactly when
n ≥ 4, for positive n. Monotonicity under enlarging blocks is Liu's
Proposition 3.2, also included in Lean here. The proof of the general
positive construction is kernel-checked. The negative endpoint for this
last equivalence is separately certified by the Python verifier in the
four-block classification archive.

Verification
------------
Use Lean 4.33.1 and the registered formal-conjectures dependency revision
9097e2f90e66d2f6244209cb1c07f7120d17ec53. Add this directory and the
pinned dependencies to LEAN_PATH, then run
  lean -o OMAStatements/S_mo_293622.olean OMAStatements/S_mo_293622.lean
  lean -o PowerAnswer.olean PowerAnswer.lean
  lean AuditPower.lean
