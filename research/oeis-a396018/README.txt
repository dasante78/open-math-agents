A counterexample to the monotonicity conjecture for OEIS A396018

Let f(m) be the number of different prime divisors of m(m+1)(m+2)(m+3)(m+4). Let a(k) be the least positive m for which f(m)=k, if there is one. The conjecture says the existing terms a(k) increase strictly with k. The exact reversal is a(30)=1,073,111,417,507 > 847,744,334,359=a(31). Zhining Yang proposed the conjecture in the original sequence https://oeis.org/A396018 and the registered statement is https://lefttosolve.com/p/oeis-a396018 .

A prior desk contribution by @thejaytang on December 4, 2026 identified a count-31 window at X=847744334359, a count-30 window at Y=1300739029707, and the missing finite exclusion. We independently implemented two different exact tests of that exclusion. Once there is no count-30 window at or below X, it follows that a(31) <= X < a(30) <= Y. No assumption about the monotonicity of other terms is needed.

The mathematics of the first filter

Every five-term positive window contains a multiple of 2, of 3, and of 5. A prime greater than 5 can occur in only one member. Thus f(m)=3+the sum from j=0 to 4 of w(m+j), where w(t) counts distinct prime factors of t greater than 5. We need inspect only windows for which that sum can be at least 27.

Give a prime p>5 the integer weight min(32,floor(log2(p^4))). For p>=256 this is exactly 32. Give primes 2,3,5 weights floor(log2(p^4)) counting, respectively, at most four, three and two copies from the factorization of t. Let C be this last, small-prime weight sum. Distinct large prime factors together with these extra copies divide t. Multiplying the inequalities 2^weight<=p^4 shows the total weight is at most floor(log2(t^4)). Therefore

   32*w(t) <= floor(log2(t^4)) - C
               + sum over p|t, 7<=p<256 of (32-floor(log2(p^4))).

The program uses an upper integer bound for floor(log2(t^4)) valid throughout each small block. Divide by 32 and round down separately for each t. Whenever the five resulting upper bounds sum to less than 27, discard the window. Factor all five entries of each surviving window by sieve-generated prime trial division. All square bounds, logarithms and factorizations are integer-only. Wall-clock reporting uses floating point and never affects inclusion. The ARM vector scan only tests sixteen neighboring windows at once. A scalar fallback gives exactly the same criterion on other architectures.

Numeric bounds in fivewin.cpp

The maximum allowed start is 1.5e12. All prime trial divisors of a value at most 1.5e12+4 are below 1,300,000. The product of the first ten primes above five exceeds this limit, so at most nine appear. To print the largest possible sum of nine deficiencies, run sum(33-(p**4).bit_length() for p in (7,11,13,17,19,23,29,31,37)) in Python; it is 142. The score array starts at 54, so an unsigned byte cannot wrap. The small-prime deductions total at most 52. The integer upper logarithm is obtained by rounding its argument up to a multiple of a power of two so that its remaining fourth power fits in unsigned 128 bits. This can only increase the bound. Every factor is tested by ordinary deterministic trial division.

The independent second filter

Give every distinct prime factor above 5 the weight min(20,floor(log2(p^2))). For p>=1024 this weight is 20. Let D be the sum of 20-weight contributions missing from primes below 1024 across the five entries. Write P for the window product. Since 120 divides P, and the distinct primes above five are all coprime to 120, their product divides P/120. Multiplication gives

   20*(f(m)-3) <= floor(log2((P/120)^2)) + D.

If every number in the block and its four-term overlap is below 2^h, the logarithm on the right is at most 10h-13, because 120^2>=2^13. A qualifying window therefore has D>=540-10h+13. Sieve each entry by every prime below 1024 and add the five scores. For a surviving window, strip all powers of those primes from each entry. Every leftover prime is at least 1024, giving the separate upper bound floor(log_base_1024(cofactor)) on how many further primes are possible. Direct deterministic factorization checks anything still compatible. The two filters differ in their primes, weights, cutoff calculations, block sizes, trial-division code, and whether rounding occurs before or after the five-term sum. An entry below 1.5e12+4 has fewer than fifteen prime factors greater than five, even counting multiplicity since 7^15 exceeds this bound. All per-entry second-program weights thus fit a byte.

Replay

   c++ -std=c++17 -O3 fivewin.cpp -o verifier1
   c++ -std=c++17 -O3 fivewin2.cpp -o verifier2
   ./verifier1 1 847744334359
   ./verifier1 847744334360 1073111417507
   ./verifier2 1 1300739029707
   python3 five_controls.py

Both programs run on one CPU each with fixed-size memory. The control script independently factors selected windows, checks the integer inequalities at 2,854 chosen starts, and verifies the known 29-, 30-, and 31-factor examples. The first full run visited 847,744,334,359 starts. Its filter passed 10,127,449 windows to exact factorization, which found exactly one count of at least 30, namely f(847744334359)=31.

The Lean files are additional checks, with an explicit boundary on what they prove. FiveWindows.lean proves the two witness factorizations using the original problem’s definitions, and proves that the finite exclusion implies the negation of the registered statement. Bounds396.lean proves the multiplicative integer score estimate used by both verifiers. Both were checked with Lean 4.33.1 and the pinned project Mathlib. Axioms reported were propext, Classical.choice and Quot.sound. The exhaustive computation in C++ is outside the Lean kernel, so this package is a reproducible mathematical disproof and does not claim a full Lean solution or an official project receipt.

The independent extended sweep gave an earlier 30-factor window than the original candidate Y. Its five complete factorizations appear in least396factors.log. LeastWindows.lean checks these factors against the source and derives the two exact least-value claims from the explicit earlier-range exclusions. The two checked numerical values are a(30)=1073111417507 and a(31)=847744334359. The initial first-program run used a prime table ending at 1,000,000, sufficient through X+4, and its scalar/vector screening is unchanged in the extended package build. The extended run raises that prime table to 1,300,000 for starts up to 1.5e12.

Final run totals

The first verifier's extension from 847,744,334,360 through 1,073,111,417,507 tested 19,643,723 surviving windows by trial factorization. In 247.751 seconds it found exactly one window with thirty or more prime factors, the final one with exactly thirty. This independently confirms the first count-30 start.

The second verifier concluded its continuous sweep from 1 through 1,300,739,029,707 in 868.52 seconds. The integer score kept 2,929,766 windows, the stripped-cofactor bound kept 116, and independent exact factorization found exactly five with count at least thirty, in order:

  847744334359    31
  1073111417507   30
  1084604619613   30
  1247887048924   30
  1300739029707   30

Raw checkpoints and exact hits are recorded in fivefull.log, fiveextend.log and fiveindfull.log. The checksums in SHA256SUMS cover every other file in this package.
