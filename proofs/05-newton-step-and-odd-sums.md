# First Newton Step Square-Divisor Criterion and Odd-Power Positive Sums


---

## Integer abc is equivalent to the first Newton step

For each reduced positive input a/c with a<c, divide the raw coordinates 7(c⁸−a⁸) and 8ac⁷ by their gcd to obtain U,V, and set H=max(U,V). Write W(x,y)=x⁸+7y⁸, and remove every factor of 2 and 7 from W(c,a) and W(U,V) to obtain B and C respectively. The square part S is Nat.floorRoot 2 (C/B²), the square root of the largest square divisor of the fresh factor. This is the actual arithmetic weight in the source hypothesis.

The uniform first-step criterion asks, for every η>0, for a real constant K such that S H ≤ K rad(UV) H^η on every input. The declaration classicalABC_of_firstStep derives the project's Iut.ClassicalABC from this hypothesis. The criterion remains a mathematical assumption.

The arithmetic estimates for a+b=c give c⁸ ≤ 56H, H ≤ 8c⁸ and rad(UV) ≤ 448 rad(abc)c⁷. The weighted octic valuation theorem applies to each prime of B, and the fresh-factor theorem then proves S≥1. For a requested abc exponent 1+ε the proof takes η=ε/(8(1+ε)), erases S, and cancels seven powers of c. All constants are uniform in the primitive addition.

Run `python3 replay.py` from this folder. For standalone replay provide lean and leanchecker 4.32.0 on PATH and point MATHLIB_DIR to the built revision recorded in replay.py. The replay compiles and kernel-checks the bundled project dependencies and the final module in a temporary directory, then compares the output to the receipt. The project definition of ClassicalABC and its license are included under dependencies. PowerPairs is from round 11. WeightedOctic, NewtonOctic and FreshFactor are from round 107.

## The converse

The module Forward applies classical abc to the primitive reduction of U⁸ + 7V⁸ = W′. Its common divisor divides 7. Writing D for the radical of that primitive triple, the elementary estimates D ≤ 7 rad(UV)rad(W′) and D ≤ (W′)³ permit the small exponent in abc to be charged to height.

The local computations modulo 16 and 49 prove that the two excluded prime powers in W together contribute at most 56. This gives H ≤ 448B. Also (BS)² divides W′, and for all positive integers N, a square divisor Z² of N gives Z rad(N) ≤ N. Combining these estimates with W′ ≤ 8H⁸ and applying abc with exponent 1+η/24 yields the first-step criterion. The equivalence theorem is `PullbackRadical.classicalABC_iff_firstStep`.


---

## Repulsion of primitive sums with partially shared coordinates

Let a+b=c and A+B=C be positive primitive sums and set M=gcd(a,A)gcd(b,B)gcd(c,C). The integer D=aC−Ac=aB−Ab=Bc−bC is divisible by M, including with repeated prime powers. Only primitivity of the first sum is required for divisibility. Indeed each of the three gcds divides D using its corresponding coordinate. They are pairwise coprime because the three coordinates of the first sum are. More generally one may use any three divisors shared in the matching slots; the product still divides D. Distinct slopes give |D|≥M.

**Orientation.** If a/c>A/C then 0<D<aB, which is sharper than either upper bound aC or Bc. If a/c<A/C, the strict mixed bound is |D|<Ab. In either case |D|<max(aB,Ab)≤max(aC,Ac). The proposed minimum min(aC,Ac) can fail by an arbitrarily large factor: (1,c−1,c) and (c−1,1,c) give |D|/min(aC,Ac)=c−2. With g=gcd(a,A)gcd(b,B), the two mixed products are multiples of g and gcd(c,C) divides |(aB/g)−(Ab/g)|. Thus a search can first divide out the known common leg factors, and then enforce the height congruence with exact integer quotients.

**Packing.** Order distinct slopes s_i=a_i/c_i increasingly for 0≤i≤n. Their adjacent gaps obey
$$
 \sum_{i<n} \frac{M_{i,i+1}}{c_i c_{i+1}} \le s_n-s_0 .
$$
Each term retains all coordinate-wise shared powers of its pair. In particular if c_i≤B and every adjacent M≥L>0, then nL≤B²(s_n−s_0). The individual gap constant is attained with growing M: for even m≥2 use (1,m−1,m),(m+1,m−1,2m), giving M=m(m−1)=|D|. These need not be abc exceptions. Rounded or permuted signatures can use the same test by matching slots consistently before computing M. It supplies no lower bound for M on unrestricted exceptional sums.

**Certificates.** SharedCoordinates.lean imports only Mathlib. The namespace ABCFanout.SharedCoordinates contains partial_dvd, modulus_dvd, divided_mixed, oriented, absolute_bound, slope_gap and weighted_packing. The natural-height convention uses c=a+b in every declaration and rational slopes. The checker enumerates all 19,701 increasing pairs of reduced slopes through c=25 and checks 50 saturated examples. Finite receipt · Lean receipt

Run python3 replay.py. Outside the archive, set MATHLIB_DIR to the built checkout at commit 81a5d257c8e410db227a6665ed08f64fea08e997 and put the Lean 4.32.0 tools lean and leanchecker on PATH. Set MATHLIB_PACKAGES_DIR only for an externally arranged package checkout. The script compares the exact numerical output, rebuilds from source with warnings as errors, checks the axiom output, and replays the module with leanchecker in a fresh directory.

## Rough-cofactor transfer

For a cutoff Y and any positive divisor n of abc, RoughCofactor defines the product outside(n,Y) of the full prime powers p^v above Y, the product roughRad(n,Y) of those primes, and excess(n,Y) of p^(v−1). The exact equality outside=roughRad·excess and divisibility roughRad | rad(abc) hold for every such divisor, including each of a,b,c. Neither primitivity nor the addition law is needed in this arithmetic step. If c≤L·outside and excess≤E, then c≤L E rad(abc). The rational interpretation of c/outside≤L is necessary: truncating natural division can lose a remainder. The real-exponent theorem allows nonnegative real L and a joint budget LE≤K rad(abc)^ε, yielding c≤K rad(abc)^(1+ε). This transfers any independently supplied effective costs and constants. Lean source · Kernel receipt

## Positive sums of two fixed odd powers

For each fixed odd m≥1, OddSumTransfer.classicalABC_iff_positiveSum identifies Iut.ClassicalABC with the power-sum bound H≤K S^(1+δ) for every δ>0, uniformly for positive coprime a,b. Here H=a^m+b^m and S=rad(a^m b^m H). Write c=a+b, R=rad(abc). The arithmetic theorem gives Q=H/c integral, S dividing RQ, cS≤HR, and H≤c^m, hence Q≤c^(m−1). To obtain a source exponent ε, take δ=ε/[m+(m−1)ε]. Since cQ≤K(RQ)^(1+δ), cancellation and the bound on Q give c≤max(1,K)^T R^(1+ε), where T=1+(1−1/m)ε. All constants are uniform in a,b at the stated fixed degree. Round 11 instead used the positive difference c^m−a^m; here both source summands remain positive powers and absolute defect is preserved without a constant loss. [Lean source](../lean/OddSumTransfer.lean) · Kernel receipt

The replay includes the original Iut/Abc/Classical.lean defining integer abc and its Apache 2.0 license. It compiles and kernel-replays that ancestor and the four round-17 modules in a clean output directory.

## Right triangle of area d from the octic squareclass

CongruentOctic.octic_area uses rational inputs with x,y positive and distinct, x²+y²=z², h>0, and z⁴+(2xy)²=dh². Put f=2xy, e=|x²−y²|, U=z⁴ and V=f². Then U−V=e² and U+V=dh², so UV(U²−V²)=d(hz²fe)². Divide the three positive Euclidean sides U²−V², 2UV, U²+V² by hz²fe. Their squares satisfy the right-triangle identity and their area is exactly d. The normalization works for every positive representative of the resulting rational squareclass. Lean source · Kernel receipt
