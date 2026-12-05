Explicit colorings for ordered Boolean blocks

Let A_1,...,A_r be the ordered blocks in Liu's binary, two-color problem. On
each A_j choose a nonempty family P_j of distinct d_j-element subsets, where
d_1 >= ... >= d_r >= 1. Assume that for each j,

  |P_j| > sum of |P_k| over k>j for which d_k=d_j.

For a subset X of the union, color X by the parity of the total number of
chosen subsets contained in X. This coloring has no monochromatic admissible
cube, for the following reason.

Fix a pivot j, a base, and its disjoint, anchored generators. For each pivot
point i write x_i for the variable selecting its generator. The indicator of
any point in the resulting union is 0, 1, or one variable x_i. An earlier
block point is constant because it precedes every generator minimum. Each
pivot point i has value exactly x_i by the anchor and disjointness conditions.
Thus each chosen subset S is a product of these indicators. Restriction of
this monomial to the cube gives 0, 1, or a single squarefree monomial of
degree at most |S| (repeated variables satisfy x_i^2=x_i).

The |P_j| pivot monomials are distinct and have degree d_j. Earlier monomials
are constants and later monomials of lower degree cannot affect one of those
coefficients. Each later monomial of equal degree can affect at most one.
The strict count ensures that some pivot monomial remains with coefficient
one. The restricted coloring is nonconstant. Indeed, summing its values on
all subsets of the surviving support T modulo two extracts this coefficient:
a monomial on a proper subset S of T occurs 2^(|T|-|S|) times, a monomial
on T occurs once, and every other monomial occurs zero times. A constant gives
an even sum because T is nonempty. This proves the criterion for the exact
ordered-block definition, including cubes in which points are unused.

For four blocks of sizes at least (3,2,2,1), use one cubic abc in the first,
one quadratic de in the second, two linear marks f,g in the third, and one
linear mark h in the last. This gives the coloring abc + de + f + g + h
modulo two. In particular this settles Liu's finite (3,3,3,3) example.

For n-point blocks, degree d supports binom(n,d) distinct monomials. Use
2^floor(log2(binom(n,d))), ..., 2, 1 monomials in consecutive blocks of that
degree, then move to degree d-1. Hence L(n) equal blocks admit a coloring,
where L(n) = sum_{d=1}^n [1 + floor(log2 binom(n,d))]. For example L(2)=3,
L(3)=5, L(4)=10, and L(5)=15. For (3,3,3,3,3) use degree and count pairs
(3,1), (2,2), (2,1), (1,2), (1,1). This is a sufficient lower bound.
It is not claimed to equal the maximum or to solve the infinite problem.

The simpler degree-two first block followed by r equal n-blocks gives all
of paper Question 4.22 for initial sizes at least 2, as detailed separately:
choose one quadratic mark-pair in the initial block and 2^(r-1),...,2,1
linear marks in its successors. It suffices that n >= 2^(r-1).
