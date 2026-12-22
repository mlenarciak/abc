# Integer triangles with a 120° angle and the abc conjecture

**[Statements](receipts/statements.txt) · [Lean sources](lean/) · [Verification log](receipts/lean.txt) · [Census](receipts/census.txt)**

Verification supplement by Max Lenarciak. Release `triangles-v1.0.1`.

For coprime positive integers $x,y$ with $x^2+xy+y^2$ a square, the two orders give two coprime sums. The last terms multiply to the triangle’s perimeter and the radicals to $2\operatorname{rad}(xy(x+y))$. These identities transfer counting bounds between sums and triangles.

The file [Classical.lean](lean/Iut/Abc/Classical.lean) defines the positive-integer abc conjecture. Here it occurs as a hypothesis or as one side of an equivalence. The sharp bounds, finite counting comparisons, elementary upper bound, descent, minima and recurrence are unconditional.

## Read the statements

[Statements.lean](Statements.lean) prints 62 definitions and structures and all 239 [kernel replay targets](lean/CheckClosure.lean) with their fully qualified names and types. For the hypotheses, see [`Family`](lean/TriangleArticle.lean#L23), [`Allowed`](lean/SharpTriangle.lean#L203), [`sums`](lean/TriangleSums.lean#L276), [`exceptions`](lean/TriangleSums.lean#L280), [`UniformEstimate`](lean/PowerEquivalence.lean#L66) and [`Restricted`](lean/PrescribedTransfer.lean#L94). In particular `Family` requires $3\mid Y$. The squarefreeness condition `Allowed` concerns an ordered parameter pair.

| Section and result | Lean declarations |
| --- | --- |
| §2. Two sums and their radicals | [`parametrize`](lean/TriangleSums.lean#L34), [`Dual.perimeter`](lean/TriangleSums.lean#L139), [`Dual.sums_lower`](lean/TriangleSums.lean#L154), [`Dual.radicals`](lean/TriangleSums.lean#L227), [`sum_height_bounds`](lean/TriangleLower.lean#L38), [`one_sum_ratio`](lean/TriangleLower.lean#L50), [`hit_gain`](lean/TriangleLower.lean#L72) |
| §3. Comparisons and threshold | [`classicalABC_iff`](lean/TriangleArticle.lean#L201), [`full_cubic_iff`](lean/TriangleArticle.lean#L209), [`reverse`](lean/TriangleComparisons.lean#L122), [`triangle_sum`](lean/ComparisonConstants.lean#L97), [`threshold`](lean/ComparisonConstants.lean#L145) |
| §3. Squarefree scale | [`squeeze`](lean/TriangleScale.lean#L47), [`classicalABC_iff`](lean/TriangleScale.lean#L155), [`restricted_iff`](lean/TriangleScale.lean#L161) |
| §4. Powers of the norm | [`power_sum`](lean/ComparisonConstants.lean#L78), [`simultaneous`](lean/PowerTransfer.lean#L172), [`classicalABC_iff`](lean/PowerEquivalence.lean#L214), [`classicalABC_iff_uniform`](lean/PowerEquivalence.lean#L220), [`balanced_transfer`](lean/PowerEndpoint.lean#L41) |
| §5. Entry condition and sharp constants | [`Allowed`](lean/SharpTriangle.lean#L203), [`sharp`](lean/SharpTriangle.lean#L341), [`equality_iff`](lean/SharpTriangle.lean#L349), [`ratio_eq`](lean/TriangleExcess.lean#L33), [`second_equality_iff`](lean/TriangleExcess.lean#L40) |
| §5. Exceptions under the condition | [`classification`](lean/TriangleExceptions.lean#L310), [`census`](lean/TriangleCensus.lean#L61), [`census_five`](lean/TriangleCensus.lean#L71), [`first_beyond`](lean/TriangleCensus.lean#L81) |
| §6. Transfers in both directions | [`count_lower`](lean/TriangleLower.lean#L182), [`count_hits`](lean/TriangleLower.lean#L188), [`count`](lean/TriangleSums.lean#L318), [`count_with_cutoff`](lean/TriangleSubcritical.lean#L79) |
| §6. Conic and lattice estimates | [`local_defect`](lean/ConicGap.lean#L241), [`chord_spacing`](lean/ConicChord.lean#L84), [`chord_class`](lean/ConicChord.lean#L107), [`conic_chord`](lean/ConicChord.lean#L145), [`lattice_count`](lean/LatticeCount.lean#L131) |
| §6. Elementary upper bound | [`sum_estimate`](lean/TriangleDensity.lean#L113), [`triangle_estimate`](lean/TriangleDensity.lean#L146), [`endpoint_count`](lean/TriangleDensity.lean#L166) |
| §§5 and 7. Powers of four and logarithmic losses | [`shell_count`](lean/TrianglePowers.lean#L53), [`all_log_powers`](lean/TriangleLog.lean#L268), [`simultaneous_endpoint`](lean/PowerEndpoint.lean#L132) |
| §7. Logistic distance and finite packing weights | [`mean_distance`](lean/LogisticMean.lean#L165), [`many_near`](lean/LogisticMean.lean#L213), [`packing_weight`](lean/LogisticMean.lean#L256) |
| §8. Descent on the cubics | [`no_point`](lean/SquareDescent.lean#L193), [`one_three`](lean/FourMarkExclusion.lean#L17), [`no_four`](lean/FourMarkExclusion.lean#L65), [`no_twice`](lean/FourMarkExclusion.lean#L133), [`three_cofactors`](lean/ThreeCofactors.lean#L64) |
| §9. Local tests and minima | [`odd_table`](lean/MinimumTables.lean#L15), [`even_table`](lean/MinimumTables.lean#L20), [`odd_minimum`](lean/CubicMinimum.lean#L64), [`even_minimum`](lean/CubicMinimum.lean#L69), [`odd_attained`](lean/CubicMinimum.lean#L79), [`even_attained`](lean/CubicMinimum.lean#L83) |
| §9. Recurrence and tripling | [`iterate`](lean/SquareRecurrence.lean#L173), [`three_sequences`](lean/SquareRecurrence.lean#L221), [`triple_chord`](lean/SquareTripling.lean#L20), [`triple_coordinates`](lean/SquareTripling.lean#L39) |
| §10. Prescribed subfamily | [`Restricted`](lean/PrescribedTransfer.lean#L94), [`transfer`](lean/PrescribedTransfer.lean#L110), [`from_sum`](lean/PrescribedABC.lean#L43), [`classicalABC_iff`](lean/PrescribedABC.lean#L197), [`restricted_iff`](lean/TriangleScale.lean#L161) |
| §10. Orders and growth | [`orders`](lean/PrescribedOrders.lean#L79), [`Restricted.support`](lean/PrescribedSupport.lean#L78), [`Restricted.growth`](lean/PrescribedGrowth.lean#L109) |

The elementary upper bound for $\lambda\ge2$ uses the chord estimate. The finite comparison (6.2) holds for $\lambda\ge9/8$. For $\mu>\lambda$, `count_with_cutoff` counts the exceptions up to the ceiling of $2^{1/(\mu-\lambda)}$ separately. In §7, `many_near` is the distance lemma, `packing_weight` bounds the sum of the positive weights of any finite set of separated centres, `shell_count` gives $E_2(4^{j+1})\ge j$, and `simultaneous_endpoint` rules out fixed logarithmic powers simultaneously for the norm exponents.

In §4, `simultaneous` and `balanced_transfer` give $3c^4/4\le k\le c^4$ and the equivalences include $h=1$. In §9 the tripling identities have denominators cleared. The group law interpretation is tested in PARI/GP. In §10, `from_sum` gives the comparison (10.2), including the height exponent $32Lh$.

The following arguments are in the paper only.

- The applications following (3.9), the progression argument in §5 and the Burgess–Norton estimate (10.5).
- The use of Bernert, Browning, Lichtman and Teräväinen in (6.4), the asymptotic lower bound in Theorem 6.1 and the area computation in §6.
- The asymptotic count in Theorem 7.1, the constants in Corollary 7.3 and the integration and density bound in Corollary 7.4.

The census through $10^{10}$ and the list through $j=90$ are finite computations. The classification and the cutoff at $1{,}398{,}100$ in §5 are Lean theorems.

## Reproduce the Lean checks

Run the following commands in this directory on a machine with Bash, Git, Lean 4.32.0 and `leanchecker`. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) pin Lean and [Mathlib at 81a5d257c8e4](https://github.com/leanprover-community/mathlib4/tree/81a5d257c8e410db227a6665ed08f64fea08e997).

```sh
sha256sum --check SHA256SUMS
```

With a built checkout of that Mathlib revision and its dependencies in the usual Lake layout, set

```sh
export MATHLIB_DIR=/path/to/mathlib
```

For a new checkout with elan, use these commands instead. This step requires network access.

```sh
lake update
lake exe cache get
```

In either case run

```sh
bash verify.sh --statements > current-statements.txt
cmp current-statements.txt receipts/statements.txt
```

Omit `--statements` and the redirection to run the proofs alone. The recorded run used the existing checkout option. [verify.sh](verify.sh) checks the Mathlib revision and Lean version, builds all 62 modules with `-DwarningAsError=true` into a fresh directory under `.lake/`, and runs `leanchecker --verbose` on each module.

[CheckClosure.lean](lean/CheckClosure.lean) then collects the dependency closure of the selected theorems. It rejects missing, unsafe and partial dependencies and any axiom outside `propext`, `Quot.sound` and `Classical.choice`. It replays the closure in an empty Lean environment, compares the types of the targets to their original types, and prints `PASS`. The driver uses Lean's kernel API, as does `leanchecker`. The two checks share a kernel.

## Reproduce the arithmetic

The recorded runs used Python 3.12.3 with the standard library, GCC 13 and PARI/GP 2.15.4. The Python scripts use assertions. Run without optimization.

```sh
bash arithmetic.sh > current-arithmetic.txt
diff -u receipts/arithmetic.txt current-arithmetic.txt
bash census.sh
```

- [arithmetic.sh](arithmetic.sh) runs seven checks. [check_descent.py](arithmetic/check_descent.py) recomputes both minima by a local sieve. The even table starts with 21,200 triples. Discarding triples with a perfect square in any position leaves 10,535 before the tests at odd primes. [check_density.py](arithmetic/check_density.py) checks the two orders and the radical directly through height 250,000.
- [census.cpp](arithmetic/census.cpp) uses the order with $3\nmid m$ and the two radical products. For $T=10^{10}$ it counts 25,680 exceptions among 1,252,267,782 triangles. It needs C++17 and `unsigned __int128`. For parallel execution use `OPENMP=1 OMP_NUM_THREADS=4 bash census.sh` with an OpenMP compiler.
- [family.gp](arithmetic/family.gp) certifies prime factors, reproduces the [40 qualifying exponents](receipts/family.txt) among $2\le j\le90$ and compares the signed tripling formula with `ellmul` on 2,040 inputs.

[census.sh](census.sh) compares the C++ and GP outputs with the recorded files. Build files are left in fresh subdirectories of `.lake/`.

## Provenance

The first eight modules in [verify.sh](verify.sh) reproduce the [earlier public sources](https://github.com/mlenarciak/abc/tree/0567a3c7f9db10f90b990a6cf44fab685ec9d05b/lean) byte for byte. The next three modules, `PythagoreanABCTransfer`, `PythagoreanABC` and `PythagoreanABCEndpoint`, differ only by a header identifying Max Lenarciak’s work in the namespace `Iut.ProofWork.Pythagorean`. The definition of `Iut.ClassicalABC` comes from the [LANA Project](https://github.com/lana-agents/iut/blob/cc0b3f63d7028561f4f2bcf53d364d73acc45549/Iut/Abc/Classical.lean). Its attribution is preserved. See the [Apache 2.0 license](LICENSE). Max Lenarciak used ChatGPT, Codex and Claude to develop and check the proofs and code.
