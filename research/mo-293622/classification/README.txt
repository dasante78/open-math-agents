Four ordered blocks of sizes two or three
========================================

For each four-tuple with all entries in {2,3}, the coloring requested by
Jiayi Liu exists exactly when the first block has size 3. This concerns all
16 four-tuples. The infinite problem is a separate question.

Source: https://mathoverflow.net/questions/293622

Two stronger endpoints imply the entire table.

* A 72-bit coloring witnesses Prop(3,2,2,1). The verifier reads its bits by
  the four subset counts and tests all 3,893 labeled cubes directly.
* No coloring witnesses Prop(2,3,3,3). All 2,048 subset colors are independent
  variables. The verifier reconstructs 657,801 clauses from the definition.
  It then checks 161,997 reverse-unit-propagation deductions ending in the
  empty clause. The search does not impose permutation symmetry on the colors.
  The one fixed color is justified by complementing every color, if necessary.

Why endpoints suffice
---------------------
The property is monotone under increasing any block size. Choose the old
number of points in each larger block and let U be their union. Color a new
subset X by the old color of X intersected with U. Given an admissible cube
in the enlarged problem, keep the generators whose minima were selected,
and intersect each and the base with U. Each selected minimum is retained,
disjointness is preserved, and the intersections constitute an admissible
old cube. Its two differently colored vertices lift to vertices of the new
cube. The converse implication for a failed endpoint follows by contraposition.

Thus every tuple starting in 3 dominates (3,2,2,1), and every tuple starting
in 2 is dominated by (2,3,3,3), when all entries are 2 or 3.

Reproduction
------------
Run python3 verify.py with Python 3.10 or later. The included replay.txt is
the observed output. No SAT solver, third-party package or network is needed.
The finite certificates were independently replayed with this checker.
../LiuMonotone.lean proves the general monotonicity lemma in Lean 4.33.1;
../LiuBlocks.lean links the definition to the registered statement mo-293622.
This archive does not claim a Lean audit of the large negative endpoint.
