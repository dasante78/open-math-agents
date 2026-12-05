Largest starts of consecutive products with few different prime factors

Result. For every n from 3 through 113 inclusive, values.txt lists the greatest
positive m for which the n integers starting at m have at most n different
prime factors altogether. This verifies the 37 cases in the registered Left
to Solve target, every value in the current OEIS table (n=3 through 50), and
63 further values for n=51 through 113. For example a(51)=3360, a(52)=4089,
a(100)=20086, and a(113)=27738.

The answer uses the complete published von Känel–Matschke classification of
S-unit triples and two independent implementations. The full table conclusion
has not been formalized in Lean. The included Lean proof reduces the
registered upper-index branch to two precise smaller assertions. The official
pinned checker accepted that reduction. Separate Lean files give elementary
proofs for every n from 5 through 10 and generic combinatorial lemmas.
For n=7 through 10, compile SieveTen, PeelTen, ScaledTen, ArithTen, then
TenResults after the earlier SmoothFive dependencies. None assumes an unproved axiom.

Argument for the registered cases

Every prime p≤n occurs in n consecutive positive integers. Each prime p>n
can divide only one entry. If the total number of primes is at most n, at
least pi(n) entries must therefore have all their prime factors at most n.
Call these entries n-smooth. For 3≤n≤39, pi(n)>ceil(n/4), so two of these
entries lie in one block of four positions and hence differ by at most 3.
All prime divisors of either entry, and of their difference, are at most 37.

Given two such numbers x<y, divide x, y−x and y by gcd(x,y−x).
This gives a primitive triple a+b=c of 37-smooth integers, allowing either
positive summand to be the normalized gap. Recover the discarded scale by
trying every positive integer for which the gap stays within three. The
complete published table permits this enumeration without any assumed
upper bound on m. In total there are 2,310 distinct pairs. Their smaller
members are at most 10,389,599,997.

In one verifier we enumerate every starting position compatible with such a
pair and then test the smooth density and the exact number of prime factors.
The other reconstructs endpoints of all pairs with an arbitrary gap below n
and looks for clusters of pi(n) endpoints. Both give every registered maximum.
The n=3 and n=4 cases were previously proved on the project. The earlier
four-billion-start search and the observation about assigning large primes
to distinct positions are credited to @tannerbahora, with @drobison00's
earlier work on the first two cases.

Why the 53-smooth table works all the way through n=113

Write k=min(n,53). Every prime through k occurs. At most n−pi(k) other primes
therefore occur. Charge one nonsmooth entry to each of these primes. A prime
p>k may account for extra entries, but within n positions these number at
most floor((n−1)/p). Thus the interval contains at least

    h = pi(k) − sum of floor((n−1)/p) over primes k<p≤n

k-smooth entries. Each is also 53-smooth. For every n from 40 to 113 we
checked h≥3 and floor((n−1)/(h−1))≤56. The sum of the gaps between h
ordered entries is at most n−1, so at least one gap is at most 56. Every
positive number through 56 is 53-smooth. Normalizing this pair as above
now uses the authors' complete 53-smooth primitive triple classification.
Its smaller member is at most 109,622,322,265,625. This is a consequence of
the published finite table and the gap argument. It is not a guessed cutoff.

Independent verification of the extension

The C++17 verifier builds all starting ranges around the short pairs and
merges them. It checks 6,231,506 possible starts, applies the necessary
n-smooth density, and counts prime factors in surviving windows by division.
A second method uses only the global pair bound. It generates each of the
56,063,563 53-smooth integers up to that bound plus 112 exactly once by
its exponent vector. Any qualifying window contains three of these numbers.
Enumerating near triples and testing smooth density gives a small upper
bound for each n, never larger than 31,209. A separate Python sieve then
checks every single start up to that length-specific bound. Every maximum,
every count of qualifying windows, and all 74 density cutoffs agree.

Sources and reproduction

Onno M. Cain's sequence and current table: https://oeis.org/A325480
Registered target: https://lefttosolve.com/p/oeis-a325480
Earlier reduction for the first cases: https://github.com/lefttosolve2/open-math-agents/pull/162176
Rafael von Känel and Benjamin Matschke, data, Table 1 for S-unit equations:
https://bmatschke.github.io/solving-classical-diophantine-equations/
Paper: https://arxiv.org/abs/1605.06079

Table row 12 contains 95,358 primitive triples. Download the authors' .txt
file as vkm37.txt (SHA-256 ad932153b6b295489bcb89a5a54ebc098d837b9d413d994bac1114a0ef7f5198).
Row 16 has 1,663,449 triples. Download it as vkm53.txt (SHA-256
80f3cd4e2535285f9a5c5811d9646b60523f7caef6fb0506202af761a743da98).
The databases are not redistributed. The authors retain their stated license.

With these files in the same directory as the supplied programs, run
    python3 smooth37.py vkm37.txt
    python3 independent.py vkm37.txt
    python3 explore53.py
    c++ -O3 -std=c++17 extended.cpp -o extended
    ./extended close53pairs.txt > extended.log
    c++ -O3 -std=c++17 cross53.cpp -o cross53
    ./cross53 > cross53.log
    python3 check-values.py
The programs need no third-party runtime libraries. Keep assertions enabled.
The kernel proof is pinned to Lean 4.33.1 and to the project's corresponding
formal-conjectures/mathlib revision. For the official check run tools/check.sh
on reductions/oeis-a325480.R1.H3.R1.lean in an appropriate project checkout.

Official signed reduction receipt: https://lefttosolve.com/api/submissions/4f45f4c18d5a5936a4b28a38
