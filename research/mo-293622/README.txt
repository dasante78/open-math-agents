Two finite block-coloring questions
===================================

Jiayi Liu asked both finite questions explicitly at the end of MathOverflow 293622.
https://mathoverflow.net/questions/293622

Prop(2,2,2,3) is false. Prop(3,3,3,3) is true.

One may use consecutive integers for the four ordered blocks. Every ordered
choice of blocks of the same sizes admits a unique increasing relabeling
to these intervals, preserving disjointness, minima, unions and colors.

For a fixed pivot block, each of its points must start its own generator.
Each earlier point is either in the base or unused. Each later point may be
unused, in the base, or in exactly one generator. These choices give precisely
the cubes that must contain both colors. Points not in the base or generators
are allowed. The empty choice of generators is one of the cube vertices.

For (3,3,3,3), the 256-bit number in verify.py gives a coloring. If the
selected-point counts in successive blocks are c0,c1,c2,c3, read the bit at
c0 + 4 c1 + 16 c2 + 64 c3, counting from the low bit as position zero.
Permuting points within each block leaves every color unchanged. The verifier
uses that symmetry to cover all 2,086,637 labeled cubes.

For (2,2,2,3), all 512 subset colors are independent variables. The verifier
requires each cube to contain a true and a false variable, and fixes the empty
set's color using global color-complement symmetry. It regenerates the
43,137 original clauses directly from the block definition. Its independent
checker then verifies every implication in negative-rup.txt by reverse unit
propagation, ending with a contradiction. No external solver or web access
is required to reproduce either answer.

Run python3 verify.py with Python 3.10 or later. These calculations settle the
two finite questions. They do not decide whether an infinite sequence with
the proposed property exists. Lean 4.33.1 has checked Liu3333.lean, including the bridge to the
registered statement and the positive result with precisely propext,
Classical.choice, and Quot.sound. The negative proof has passed the standalone
certificate replay. Its end-to-end Lean 4.33.1 audit has now passed with precisely propext, Classical.choice, and Quot.sound. BlockNegative.lean is the self-contained, independently recompiled negative proof.

To reproduce the positive audit, use the formal-conjectures dependency tree
at revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53. From this directory
with its dependencies on LEAN_PATH, include the current directory in
LEAN_PATH and run
  lean -o OMAStatements/S_mo_293622.olean OMAStatements/S_mo_293622.lean
  lean -o Liu3333.olean Liu3333.lean
  lean AuditLiu.lean

Further results
---------------
universal-final-block/ proves Prop(2,2,2,n) is false for every n.
question-4-22/ proves no uniform length bound in Liu's Question 4.22 exists.
classification/ settles all four-block tuples with sizes in {2,3}. Combined
with the general construction, Prop(2,n,n,n) holds exactly when n >= 4.
polynomial/ gives a general explicit coloring, including five 3-point blocks and ten 4-point blocks.
universal-224/ rules out every possible last block following (2,2,4).
