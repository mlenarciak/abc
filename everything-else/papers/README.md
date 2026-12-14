# Research papers for review

These drafts by Max Lenarciak (dltviaggi.it) give the mathematical arguments behind selected entries in the [proof catalog](../CATALOGUE.md). AI assisted with the arguments, writing and checks. Each proof note links to the relevant formal statements or arithmetic tests and describes their scope. The written proofs need independent mathematical review.

For the main result, see the [signed integer abc paper](../../integer-abc.pdf) and [Lean proof](../../lean/IntegerABC.lean). The upper bounds in the main derivation and its refinements use [OpenAI's proof](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1). Earlier drafts preserve the questions and limitations of each approach as written. [Paper 00](effective-abc-and-the-mordell-benchmark.pdf) gives the benchmark and quartic consequences.

[Papers 00T–00X](../proofs/00t-smaller-integer-abc-cutoffs.md) compare five smaller tower indices. [Paper 00X](filiform-masks.pdf) gives the index 14 at exponent 11/10. [Paper 00Y](filiform-rigidity.pdf) explains when its coordinate count is forced.

[Paper 00N](sharp-width-in-placewise-approximation.pdf) and [Papers 00R–00S](../proofs/00r-matrix-loss.md) give bounds for the tensor and matrix steps. [Papers 00O–00Q](../proofs/00o-clipped-count-and-square-divisors.md) cover the count, square divisors and Witt carries.

[Papers 00Z.1–00Z.3](../proofs/00z-large-abc-ratios.md) give the coefficient 6.85885 for large abc ratios and count examples with specified divisors or distinct heights. The [Lean proof with coefficient 6.78891681](../upstream/packing/README.md) uses a separate quartic certificate.

[Paper 00M](packing-and-extreme-abc-triples.pdf) bounds the density of translative packings of cross-polytopes. It uses this bound and Bright's lattice construction to give large ratios on the lower-bound side of abc. The [guide](../proofs/00m-packing-and-extreme-abc-triples.md) includes the arithmetic certificate and describes the scope of each check.

Papers 00H, 00J and 00K study [ordinary determinants and placewise low-rank approximation](../proofs/00h-comparison-and-rank.md). Paper 00H combines two kinds of divisibility. Paper 00J gives a sharp limiting constant. Paper 00K constructs rational examples at fixed rank ratio, proves exact sign equations near equality and solves an integral extremal problem for infinitely many dimensions.

[Paper 00I](the-optimal-abc-multiplier.pdf) uses a strict margin to bound the height of every maximizer for the best uniform multiplier. The [Lean proof](../upstream/optimal/README.md) compares the indices in the same tower.

[Paper 00L](quality-records-and-transcendental-exponents.pdf) studies maximum quality, prescribed multipliers, and switches of winning pair. The [Lean guide](../upstream/records/README.md) separates the height and transcendence inputs.

[Paper 00G](from-local-savings-to-integer-abc.pdf) isolates the comparison that converts local savings into a contradiction. See the [Lean derivation](../upstream/direct/README.md) for a separate, smaller graph using OpenAI's proof machinery.

Papers 00D, 00E and 00F give the [asymmetric and quartic cutoffs](../proofs/00d-asymmetric-radical-bounds.md). Read 00D for the moving square divisors, 00E for general triples and quartic weights, and 00F for the numerical schedule. Their [Lean entrypoint](../upstream/compact/ABCCompact.lean) includes Paper 00.

Papers 00A, 00B and 00C give the first improvements. Read 00A for the main statements, 00B for the directional count and 00C for the digit schedule. Their [Lean entrypoint](../upstream/refinements/ABCRefined.lean) includes the direct application from Paper 00.

For the integer equivalences start with paper 01. On the benchmark, paper 03 treats local orders and papers 04, 05 and 11 restrict the form of a large square divisor. Papers 06 and 07 give mean and pointwise bounds for elliptic gcds. Papers 08–13 treat sparse representations. Paper 12 strengthens the uniform estimate in paper 10, and paper 13 gives explicit constants in the five-digit case. Paper 14 gives three bounds for the logarithmic discriminant of an elliptic curve and specifies the analytic inputs for each. Paper 15 works out a finite interpolation problem with four directions. Paper 16 proves a general interpolation theorem and the strongest conductor estimates of the three. It uses Paper 14 and is independent of the numerical rank in Paper 15.

Paper 17 proves a lower bound for the covolume of a lattice of logarithms. It applies the result to ideal class orders and squarefree parts of sums of two squares.

Paper 18 studies the leading constant in a bound for the double logarithm of the largest term in an integer abc triple and the exponents required to approach that constant.

Paper 19 uses trinomials with controlled discriminants to bound the squarefree parts of sums and differences. It gives a benchmark lower bound beyond every fixed power of the index. It includes a direct proof of the required interpolation estimate. Paper 20 gives a growing exponent and a discriminant estimate with explicit conditions on the degree, the number of units and the allowed primes. Paper 21 improves the bound using projective congruences, with a stronger conclusion for powers of one rational number.

Paper 22 returns to integer triples and proves a decay estimate for the contribution of small primes and exact agreement of certain exponent means at the limiting constant of Paper 18. Paper 23 excludes that constant by comparing ranks at a denominator prime. Paper 24 gives an extra iterated logarithm in the integer bound using two independent interpolation primes. Paper 25 gives a power improvement when only a bounded number of primes on two sides have large exponents. Paper 26 forces matching linear combinations of prime exponents on any two sides when the radical is sufficiently small. Paper 27 derives a lower bound for the largest base in the generalized Fermat equation from Pasten’s local estimates. Its determinant example gives a weaker exponent without a radical hypothesis. Paper 28 bounds the product of the orders of several independent congruences, including at a composite modulus.

Paper 29 counts the triples with bounded radical in a range of large heights. It allows all prime factors to vary.

Paper 30 uses weighted Taylor coefficients on a torus to improve Paper 28. In fixed rank the cost for one relation is now linear in the logarithm of the largest coefficient.

Paper 31 improves the count in Paper 29 at a fixed multiple of the square-root cutoff. A separate theorem counts solutions expressed as two monomials with independently varying integer bases and exponents.

Paper 32 uses one determinant over many primes. Its mean estimate for Fermat quotient valuations separates the generator heights from the size of the exponents and extends to number fields.

Paper 33 gives a lower bound with exponent $3/5$ for the greatest prime factor of every sufficiently late term of a nondegenerate integer binary recurrence. It measures the contribution of large primes after removing a prime square in the benchmark.

Paper 34 gives two bounds for rational primes below primitive divisors in number fields. The first is uniform within each fixed field. The second counts exceptional orders uniformly in bounded degree, using arithmetic progressions to sum over divisors.

Paper 35 bounds the logarithm of the number of large triples by $O(U^{3/4}(\log U)^{1/4})$ at the cutoff from Paper 31. See Section 3 for the local estimate when a Jacobian is divisible by the chosen prime.

Paper 36 bounds the index of a common divisor of $p\pm1$ and $Q\pm1$ when $p^2$ divides the benchmark value and $Q>1$ divides its predecessor. The Lean proof includes the Pell descent and both independent signs.

Paper 37 controls prime powers using the size of the prime and the residue order together. Section 6 gives an elementary bound on primes of small order in the squarefree part, independent of the interpolation argument.

Paper 38 raises the signed index exponent of Paper 36 from $1/16$ to $1/4$ up to the midpoint. It allows moving rational coefficients with explicit dependence on their size. The key integer is in (10).

Paper 39 gives an ineffective exponent $13/60$ over the full range of divisors for fixed rational shifts. A limiting polynomial survives the two multiplicity constraints at one parameter. Section 7 rules out extending it to first order.

Paper 40 estimates simultaneous approximation to a large square divisor at infinity and at $29$. It gives a distance bound for the square root of the remaining cofactor and covers several sparse moduli at once.

Paper 41 improves the small-order bound of Paper 37 to $G^{7/5}\log^{1/5}(2G)$. Lemma 4 gives a count for points of bounded exponent on a plane curve that is uniform in the heights of the curve and the subgroup generators.

Paper 42 treats algebraic power series at two powers of a fixed integer with arbitrarily different exponents. Theorem 4 classifies infinite families in $P(y)=a q^{-n}+b q^{-m}$ for polynomials whose real zeros are rational and simple.

Paper 43 treats monic equations in any fixed number of powers of one element of a number field. Section 8 applies it to polynomial values, the signed digit count of integer roots, and algebraic relations for a large square divisor or the remaining cofactor.

Paper 44 bounds the smaller factor of a divisor pair in terms of the number of signed powers needed to represent either factor as a quotient. Theorem 1 is effective even when the number of terms grows. The higher-degree result uses Paper 43.

Paper 45 gives the seven integer exponent pairs for which $1+2^m+3^n$ is a rational square. The complete classification is formalized in Lean, including Leitner's three nonnegative cases.

Paper 46 allows different prime bases and arbitrarily separated growth rates. It gives a divisor estimate for quotients of bounded sums of rational units, and a divisibility result under additional conditions on an algebraic equation for the cofactor.

Paper 47 bounds how many affine families are needed to describe all rational roots on a power grid. The bound is uniform over integer bases. For divisors this gives a computable bound on the number of exceptions under a fixed digit and degree budget.

Paper 48 allows sums of almost units. It determines the distribution of prime factors over places of finite extensions in a field of rational sequences. It also bounds approximation to a square divisor at fixed places and modulo moving integers.

Paper 49 uses the degrees of the primary factors of a special fiber to test a proposed auxiliary equation at a moving prime. Its composite version also controls how many prime factors a divisor needs.

Paper 50 bounds how much prime-power mass two Pell approximations can share at separated scales. It gives a quantitative lower bound on the number of signed base-29 digits in a square root of a divisor with small cofactor.

Paper 51 proves that long digit intervals in large power divisors have growing nonzero count. It also excludes equal blocks at a shorter length and gives the exact limit of its interpolation inequality.

Paper 52 bounds polynomial values at the individual fractional parts of algebraic powers and gives the trace substitutions needed for integral bases.

Paper 53 bounds common divisors of polynomials in rounded powers. For the benchmark it rules out large square divisors given by rational functions of rounded sums in a fixed number field.

| Paper | Article (PDF) | Source | Proof notes |
| --- | --- | --- | --- |
| 00 | [Effective abc, moving squarefree kernels and the Mordell benchmark](effective-abc-and-the-mordell-benchmark.pdf) | [TeX](effective-abc-and-the-mordell-benchmark.tex) | [00](../proofs/00-effective-abc.md) · [Verification](../upstream/VERIFICATION.txt) |
| 00A | [Smaller explicit bounds for effective abc](refining-effective-abc.pdf) | [TeX](refining-effective-abc.tex) | [00A](../proofs/00a-refining-effective-abc.md) · [Verification](../upstream/refinements/README.md) |
| 00B | [A stop-loss estimate for effective radical bounds](geometric-stop-losses.pdf) | [TeX](geometric-stop-losses.tex) | [00A](../proofs/00a-refining-effective-abc.md) · [Verification](../upstream/refinements/README.md) |
| 00C | [A smaller digit parameter for effective abc](smaller-digits.pdf) | [TeX](smaller-digits.tex) | [00A](../proofs/00a-refining-effective-abc.md) · [Verification](../upstream/refinements/README.md) |
| 00D | [Asymmetric radical bounds for sums with small support](asymmetric-radical-bounds.pdf) | [TeX](asymmetric-radical-bounds.tex) | [00D](../proofs/00d-asymmetric-radical-bounds.md) · [Verification](../upstream/compact/README.md) |
| 00E | [Two degrees in the effective radical inequality](two-degrees.pdf) | [TeX](two-degrees.tex) | [00D](../proofs/00d-asymmetric-radical-bounds.md) · [Verification](../upstream/compact/README.md) |
| 00F | [The height cost of a compact digit schedule](compact-height-schedule.pdf) | [TeX](compact-height-schedule.tex) | [00D](../proofs/00d-asymmetric-radical-bounds.md) · [Verification](../upstream/compact/README.md) |
| 00G | [From local savings to integer abc](from-local-savings-to-integer-abc.pdf) | [TeX](from-local-savings-to-integer-abc.tex) | [00G](../proofs/00g-from-local-savings-to-integer-abc.md) · [Verification](../upstream/direct/README.md) |
| 00H | [One determinant, many local choices](one-determinant-and-many-primes.pdf) | [TeX](one-determinant-and-many-primes.tex) | [00H](../proofs/00h-comparison-and-rank.md) · [Verification](../upstream/comparison/README.md) |
| 00I | [The optimal abc multiplier](the-optimal-abc-multiplier.pdf) | [TeX](the-optimal-abc-multiplier.tex) | [00I](../proofs/00i-optimal-multiplier.md) · [Verification](../upstream/optimal/README.md) |
| 00J | [Entropy and placewise rank approximation](entropy-and-placewise-rank.pdf) | [TeX](entropy-and-placewise-rank.tex) | [00H](../proofs/00h-comparison-and-rank.md) · [Verification](../upstream/comparison/README.md) |
| 00K | [Integer matrices near the entropy bound](integer-matrices-near-the-entropy-bound.pdf) | [TeX](integer-matrices-near-the-entropy-bound.tex) | [00H](../proofs/00h-comparison-and-rank.md) · [Verification](../upstream/comparison/README.md) |
| 00L | [Quality records and transcendental exponents](quality-records-and-transcendental-exponents.pdf) | [TeX](quality-records-and-transcendental-exponents.tex) | [00L](../proofs/00l-quality-and-switches.md) · [Verification](../upstream/records/README.md) |
| 00M | [Packing cross-polytopes and constructing large abc ratios](packing-and-extreme-abc-triples.pdf) | [TeX](packing-and-extreme-abc-triples.tex) | [00M](../proofs/00m-packing-and-extreme-abc-triples.md) · [Certificate](../proofs/checks/check_polynomial_packing.py) |
| 00N | [Sharp width in placewise tensor approximation](sharp-width-in-placewise-approximation.pdf) | [TeX](sharp-width-in-placewise-approximation.tex) | [Guide](../proofs/00n-sharp-width.md) · [Verification](../upstream/width/README.md) |
| 00O | [A clipped count for the uniform radical estimate](clipped-count.pdf) | [TeX](clipped-count.tex) | [Guide](../proofs/00o-clipped-count-and-square-divisors.md) · [Verification](../upstream/advances/README.md) |
| 00P | [Square divisors and asymmetric Witt orders](square-divisors.pdf) | [TeX](square-divisors.tex) | [Guide](../proofs/00o-clipped-count-and-square-divisors.md) · [Verification](../upstream/advances/README.md) |
| 00Q | [A commutator of Witt carries and the Legendre supersingular polynomial](witt-carries.pdf) | [TeX](witt-carries.tex) | [Guide](../proofs/00o-clipped-count-and-square-divisors.md) · [Verification](../upstream/advances/README.md) |
| 00R | [The exact matrix loss in placewise approximation](exact-matrix-loss.pdf) | [TeX](exact-matrix-loss.tex) | [Guide](../proofs/00r-matrix-loss.md) · [Verification](../upstream/choice/README.md) |
| 00S | [Rational exceptions in placewise approximation](rational-matrix-exceptions.pdf) | [TeX](rational-matrix-exceptions.tex) | [Guide](../proofs/00r-matrix-loss.md) · [Verification](../upstream/choice/README.md) |
| 00T | [A smaller search for the integer abc multiplier](a-smaller-integer-abc-search.pdf) | [TeX](a-smaller-integer-abc-search.tex) | [Guide](../proofs/00t-smaller-integer-abc-cutoffs.md) · [Verification](../upstream/jet/README.md) |
| 00U | [A shared interpolation budget for the effective radical inequality](shared-interpolation.pdf) | [TeX](shared-interpolation.tex) | [Guide](../proofs/00t-smaller-integer-abc-cutoffs.md) · [Verification](../upstream/mixed/README.md) |
| 00V | [A multiplicative correction for effective abc](multiplicative-correction.pdf) | [TeX](multiplicative-correction.tex) | [Guide](../proofs/00t-smaller-integer-abc-cutoffs.md) · [Verification](../upstream/bezout/README.md) |
| 00W | [From 19 to 18 in the effective abc index](interpolation-and-the-abc-index.pdf) | [TeX](interpolation-and-the-abc-index.tex) | [Guide](../proofs/00t-smaller-integer-abc-cutoffs.md) · [Verification](../upstream/widecap/README.md) |
| 00X | [Filiform masks for effective abc](filiform-masks.pdf) | [TeX](filiform-masks.tex) | [Guide](../proofs/00t-smaller-integer-abc-cutoffs.md) · [Verification](../upstream/filiform/README.md) |
| 00Y | [How many Witt coordinates does a mask need?](filiform-rigidity.pdf) | [TeX](filiform-rigidity.tex) | [Guide and verification](../upstream/rigidity/README.md) |
| 00Z.1 | [Spectral projections for packing cross-polytopes](spectral-packing.pdf) | [TeX](spectral-packing.tex) | [Guide](../proofs/00z-large-abc-ratios.md) · [Checks](../scripts/spectral-packing/README.md) |
| 00Z.2 | [Counting exceptional abc triples](counting-exceptional-abc.pdf) | [TeX](counting-exceptional-abc.tex) | [Guide](../proofs/00z-large-abc-ratios.md) · [Checks](../scripts/counting-exceptional-abc/README.md) |
| 00Z.3 | [Airy functions and exceptional abc triples](airy-endpoint.pdf) | [TeX](airy-endpoint.tex) | [Guide](../proofs/00z-large-abc-ratios.md) · [Checks](../scripts/airy-endpoint/README.md) |
| W1 | [A sharp degree bound for inverse Witt units](inverse-witt-units.pdf) | [TeX](inverse-witt-units.tex) | [Lean and checks](../upstream/witt/README.md) |
| W2 | [Exact rounding of degrees for inverse Witt units](witt-rounding.pdf) | [TeX](witt-rounding.tex) | [Lean and checks](../upstream/witt/rounding/README.md) |
| W3 | [The degree region for inverse Witt units](inverse-witt-frontier.pdf) | [TeX](inverse-witt-frontier.tex) | [Lean and checks](../upstream/witt/frontier/README.md) |
| W3a | [Degree pairs for inverse Witt units](witt-degree-pairs.pdf) | [TeX](witt-degree-pairs.tex) | [Extended proof](../upstream/witt/region/README.md) |
| W3b | [Scalar separation in inverse Witt coordinates](scalar-separation.pdf) | [TeX](scalar-separation.tex) | [Scope of the Lean proof](../upstream/witt/region/README.md#scalar-separation) |
| W4 | [Three shifts and exponential Witt length](three-shifts.pdf) | [TeX](three-shifts.tex) | [Proof and scope](../upstream/witt/length/README.md) |
| W5 | [Mixed degree bounds for inverse Witt units](mixed-witt-degrees.pdf) | [TeX](mixed-witt-degrees.tex) | [Lean and checks](../upstream/witt/mixed/README.md) |
| W6 | [Amplitude descent and exponential Witt length](amplitude-descent.pdf) | [TeX](amplitude-descent.tex) | [Proof and scope](../upstream/witt/descent/README.md) |
| 01 | [Two norms and one elliptic denominator in the integer abc conjecture](two-norms-one-denominator.pdf) | [TeX](two-norms-one-denominator.tex) | [93](../proofs/93-two-norms-and-one-denominator.md) · [94](../proofs/94-two-prime-denominator-support.md) |
| 02 | [Prime powers shared by sparse sets of exponential values](prime-powers-in-a-band.pdf) | [TeX](prime-powers-in-a-band.tex) | [95](../proofs/95-prime-powers-in-a-band.md) |
| 03 | [The prime above 29 and primitive norms in a Pell family](two-coordinates.pdf) | [TeX](two-coordinates.tex) | [97](../proofs/97-two-real-coordinates.md) |
| 04 | [Prime powers and simultaneous approximation for Gaussian divisors](gaussian-prime-powers.pdf) | [TeX](gaussian-prime-powers.tex) | [99](../proofs/99-allocation-of-gaussian-prime-powers.md) |
| 05 | [Power divisors in short progressions along exponential sequences](power-divisors-in-short-progressions.pdf) | [TeX](power-divisors-in-short-progressions.tex) | [100](../proofs/100-square-divisors-in-short-progressions.md) · [102](../proofs/102-higher-powers-in-short-progressions.md) |
| 06 | [An unconditional mean bound for two elliptic divisibility sequences](mean-elliptic-gcd.pdf) | [TeX](mean-elliptic-gcd.tex) | [101](../proofs/101-mean-elliptic-gcd.md) |
| 07 | [Pointwise bounds for parts of an elliptic gcd on Gaussian twists](hermitian-elliptic-gcd.pdf) | [TeX](hermitian-elliptic-gcd.tex) | [103](../proofs/103-hermitian-elliptic-gcd.md) |
| 08 | [Perfect powers on a grid of powers of one integer](powers-at-separated-scales.pdf) | [TeX](powers-at-separated-scales.tex) | [104](../proofs/104-powers-at-separated-scales.md) |
| 09 | [Counting sparse powers by the dimension of their support](counting-sparse-powers.pdf) | [TeX](counting-sparse-powers.tex) | [105](../proofs/105-counting-sparse-powers.md) |
| 10 | [A uniform lower bound for the digits of a perfect power](uniform-digits-of-powers.pdf) | [TeX](uniform-digits-of-powers.tex) | [106](../proofs/106-uniform-digits-of-powers.md) |
| 11 | [Digits of projections of Gaussian divisors](gaussian-projections.pdf) | [TeX](gaussian-projections.tex) | [107](../proofs/107-gaussian-projections.md) |
| 12 | [Interpolation and a uniform bound for sparse powers](interpolation-for-sparse-powers.pdf) | [TeX](interpolation-for-sparse-powers.tex) | [108](../proofs/108-interpolation-for-sparse-powers.md) |
| 13 | [An absolute exponent bound for five digits in any base](five-digits-any-base.pdf) | [TeX](five-digits-any-base.tex) | [109](../proofs/109-five-digits-any-base.md) |
| 14 | [A sublinear conductor bound for the logarithmic discriminant of an elliptic curve](cubic-traces-and-conductors.pdf) | [TeX](cubic-traces-and-conductors.tex) | [110](../proofs/110-cubic-traces-and-conductors.md) |
| 15 | [Four small ideals and the conductor of an elliptic curve](four-ideals.pdf) | [TeX](four-ideals.tex) | [111](../proofs/111-four-ideals.md) |
| 16 | [Interpolation on layers and small ideals in cubic fields](interpolation-on-layers.pdf) | [TeX](interpolation-on-layers.tex) | [112](../proofs/112-interpolation-on-layers.md) |
| 17 | [Squarefree parts of sums of two squares with fixed prime support](squarefree-parts-of-two-squares.pdf) | [TeX](squarefree-parts-of-two-squares.tex) | [113](../proofs/113-squarefree-parts-of-two-squares.md) |
| 18 | [Small radicals and large exponents in abc triples](small-radicals-large-exponents.pdf) | [TeX](small-radicals-large-exponents.tex) | [114](../proofs/114-small-radicals-large-exponents.md) |
| 19 | [Squarefree parts of sums and differences of supported integers](trinomial-covers-and-squarefree-parts.pdf) | [TeX](trinomial-covers-and-squarefree-parts.tex) | [115](../proofs/115-trinomial-covers-and-squarefree-parts.md) |
| 20 | [Squarefree parts with a growing exponent](squarefree-parts-with-a-growing-exponent.pdf) | [TeX](squarefree-parts-with-a-growing-exponent.tex) | [116](../proofs/116-squarefree-parts-with-a-growing-exponent.md) |
| 21 | [Kummer roots and projective congruences for squarefree parts](kummer-roots-and-projective-congruences.pdf) | [TeX](kummer-roots-and-projective-congruences.tex) | [117](../proofs/117-kummer-roots-and-projective-congruences.md) |
| 22 | [Interpolation and the mean exponents of large primes in abc triples](interpolation-and-mean-exponents.pdf) | [TeX](interpolation-and-mean-exponents.tex) | [118](../proofs/118-interpolation-and-mean-exponents.md) |
| 23 | [Two interpolation scales and a strict bound for abc triples](two-interpolation-scales.pdf) | [TeX](two-interpolation-scales.tex) | [119](../proofs/119-two-interpolation-scales.md) |
| 24 | [Two interpolation primes and signed rounding in the abc problem](two-primes-and-signed-rounding.pdf) | [TeX](two-primes-and-signed-rounding.tex) | [120](../proofs/120-two-primes-and-signed-rounding.md) |
| 25 | [Prime powers covering two sides of an abc triple](prime-powers-on-two-sides.pdf) | [TeX](prime-powers-on-two-sides.tex) | [121](../proofs/121-prime-powers-on-two-sides.md) |
| 26 | [Simultaneous relations among the exponents of an abc triple](simultaneous-relations.pdf) | [TeX](simultaneous-relations.tex) | [122](../proofs/122-simultaneous-relations.md) |
| 27 | [A lower bound for the bases in the generalized Fermat equation](bases-of-generalized-fermat-equations.pdf) | [TeX](bases-of-generalized-fermat-equations.tex) | [123](../proofs/123-bases-of-generalized-fermat-equations.md) |
| 28 | [Simultaneous high orders of rational power products](simultaneous-order-product.pdf) | [TeX](simultaneous-order-product.tex) | [124](../proofs/124-simultaneous-order-product.md) |
| 29 | [Counting large primitive triples with bounded radical](counting-large-triples.pdf) | [TeX](counting-large-triples.tex) | [125](../proofs/125-counting-large-triples.md) |
| 30 | [Weighted jets and simultaneous orders of rational power products](weighted-jets-and-orders.pdf) | [TeX](weighted-jets-and-orders.tex) | [126](../proofs/126-weighted-jets-and-orders.md) |
| 31 | [Counting primitive triples with variable bases and exponents](variable-exponent-triples.pdf) | [TeX](variable-exponent-triples.tex) | [127](../proofs/127-variable-exponent-triples.md) |
| 32 | [A mean bound for Fermat quotients of power products](mean-power-products.pdf) | [TeX](mean-power-products.tex) | [128](../proofs/128-mean-power-products.md) |
| 33 | [The contribution of large primes in binary recurrences](largest-prime-binary.pdf) | [TeX](largest-prime-binary.tex) | [129](../proofs/129-largest-prime-binary.md) |
| 34 | [Large rational primes below primitive divisors in number fields](rational-primes-below-primitive-divisors.pdf) | [TeX](rational-primes-below-primitive-divisors.tex) | [130](../proofs/130-rational-primes-below-primitive-divisors.md) |
| 35 | [Counting large triples by local deformation](counting-triples-by-local-deformation.pdf) | [TeX](counting-triples-by-local-deformation.tex) | [131](../proofs/131-counting-triples-by-local-deformation.md) |
| 36 | [Common divisors of signed neighbors of square divisors](signed-neighbors-of-square-divisors.pdf) | [TeX](signed-neighbors-of-square-divisors.tex) | [132](../proofs/132-signed-neighbors-of-square-divisors.md) |
| 37 | [Orders and progressions for prime powers in shifted geometric sequences](orders-and-progressions.pdf) | [TeX](orders-and-progressions.tex) | [133](../proofs/133-orders-and-progressions.md) |
| 38 | [Rational residues at square divisors up to the midpoint](midpoint-index.pdf) | [TeX](midpoint-index.tex) | [134](../proofs/134-midpoint-index.md) |
| 39 | [Two divisibilities at moving square divisors](two-divisibilities.pdf) | [TeX](two-divisibilities.tex) | [135](../proofs/135-two-divisibilities.md) |
| 40 | [Sparse congruences and approximation to square roots](sparse-congruences.pdf) | [TeX](sparse-congruences.tex) | [136](../proofs/136-sparse-congruences.md) |
| 41 | [Small orders in shifted geometric sequences](small-orders.pdf) | [TeX](small-orders.tex) | [137](../proofs/137-small-orders.md) |
| 42 | [Rational values of algebraic series on two scales](algebraic-series.pdf) | [TeX](algebraic-series.tex) | [138](../proofs/138-algebraic-series.md) |
| 43 | [Algebraic equations on a grid of powers](algebraic-grids.pdf) | [TeX](algebraic-grids.tex) | [139](../proofs/139-algebraic-grids.md) |
| 44 | [Divisors with sparse numerators and denominators](sparse-divisors.pdf) | [TeX](sparse-divisors.tex) | [140](../proofs/140-sparse-divisors.md) |
| 45 | [Rational squares from powers of two and three](two-three-squares.pdf) | [TeX](two-three-squares.tex) | [141](../proofs/141-two-three-squares.md) |
| 46 | [Algebraic equations at a common place](paths-of-algebraic-branches.pdf) | [TeX](paths-of-algebraic-branches.tex) | [142](../proofs/142-paths-of-algebraic-branches.md) |
| 47 | [Bounding the number of families on a power grid](counting-power-grid-families.pdf) | [TeX](counting-power-grid-families.tex) | [143](../proofs/143-counting-power-grid-families.md) |
| 48 | [Divisors represented by sums of almost units](almost-units-and-moving-primes.pdf) | [TeX](almost-units-and-moving-primes.tex) | [144](../proofs/144-almost-units-and-moving-primes.md) |
| 49 | [Moving primes and the degrees of special fibers](moving-primes-and-special-fibers.pdf) | [TeX](moving-primes-and-special-fibers.tex) | [145](../proofs/145-moving-primes-and-special-fibers.md) |
| 50 | [Prime factors across two scales](prime-factors-across-two-scales.pdf) | [TeX](prime-factors-across-two-scales.tex) | [146](../proofs/146-prime-factors-across-two-scales.md) |
| 51 | [Interior digits of large power divisors](interior-digits-of-divisors.pdf) | [TeX](interior-digits-of-divisors.tex) | [147](../proofs/147-interior-digits-of-divisors.md) |
| 52 | [Polynomial bounds for fractional parts of powers](polynomials-at-fractional-powers.pdf) | [TeX](polynomials-at-fractional-powers.tex) | [148](../proofs/148-polynomials-at-fractional-powers.md) |
| 53 | [Divisors and integer parts of algebraic powers](divisors-and-integer-parts.pdf) | [TeX](divisors-and-integer-parts.tex) | [149](../proofs/149-divisors-and-integer-parts.md) |

## Rebuild

Each TeX file is self-contained. Run `python3 papers/build.py` from `everything-else/` with pdfLaTeX, New TX and the standard LaTeX packages installed. To rebuild a single file use its stem, for example `python3 papers/build.py five-digits-any-base`. The script makes two or three passes with shell escape disabled. It fixes the PDF timestamp and uses a temporary directory for intermediate files. Byte-for-byte comparisons require matching fonts and TeX versions.
