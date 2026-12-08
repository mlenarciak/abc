# Alternate Formulations of the Integer abc Conjecture and Their Equivalence Proofs

A self-contained collection of **Lean 4 kernel-verified** and written equivalence proofs relating the classical integer `abc` conjecture (`Iut.ClassicalABC` / `Iut.ClassicalABCInt`) to specialized Diophantine, geometric, binary-form, and elliptic-curve formulations — including the **120-degree triangle `(u, v)` formulation** and its three-square and moving-squarefree-kernel refinements.

Every Lean module in `lean/` imports only Mathlib (commit `81a5d257c8e410db227a6665ed08f64fea08e997`, Lean `4.32.0`), contains **zero `sorry`s** and **zero custom axioms**, and has been compiled with `-DwarningAsError=true` and independently kernel-replayed with `leanchecker` (see [`VERIFICATION.txt`](VERIFICATION.txt)).

> **Note:** These theorems prove equivalences (`↔`) and sufficient criteria (`→`) between propositions without assuming or proving the `abc` conjecture itself.

---

## Base Statements

Defined in [`lean/Iut/Abc/Classical.lean`](lean/Iut/Abc/Classical.lean):

- **`Iut.ClassicalABC`**: For every $\varepsilon > 0$ there exists $C \in \mathbb{R}$ such that for all coprime positive integers $a, b$ with $a + b = c$,
  $$c \le C \cdot \operatorname{rad}(abc)^{1+\varepsilon}.$$
- **`Iut.ClassicalABCInt`**: Symmetric signed form over $\mathbb{Z}$ ($a + b + c = 0$, $a, b, c \neq 0$, $\gcd(a,b)=1$, $\max(|a|,|b|,|c|) \le C \cdot \operatorname{rad}(abc)^{1+\varepsilon}$).
- **`Iut.classicalABC_iff_int`**: `ClassicalABC ↔ ClassicalABCInt`.

---

## Featured: The `(u, v)` 120-Degree Triangle Family

Three tightly coupled Lean-verified equivalences reduce full integer `abc` to primitive integer triangles with a $120^\circ$ angle, i.e., coprime positive pairs $(u, v)$ with $u^2 + uv + v^2 = \square$ (see [`proofs/01-uv-120-degree-triangles.md`](proofs/01-uv-120-degree-triangles.md)):

1. **Primitive 120-degree triangles** ([`lean/Equivalence.lean`](lean/Equivalence.lean), `Triangle.classicalABC_iff`):
   Integer `abc` holds if and only if for every $\varepsilon > 0$ there exists $K > 0$ such that every coprime positive pair $u, v$ with $u^2 + uv + v^2 = \square$ satisfies
   $$(u + v)^2 \le K \cdot \operatorname{rad}\bigl(uv(u + v)\bigr)^{1+\varepsilon}.$$
   *Reverse transfer:* From coprime $a > b > 0$, take $S = b(2a + b)$ and $T = (a - b)(a + b)$ divided by $\gcd(S, T) \mid 3$; then $S^2 + ST + T^2 = (a^2 + ab + b^2)^2$, $c^2 \le 6(u+v)$, and $\operatorname{rad}(uv(u+v)) \le 4c^3\operatorname{rad}(abc)$, giving full `abc` at $\delta = \varepsilon/(4 + 3\varepsilon)$.

2. **Three prescribed square parameters** ([`lean/Pythagorean.lean`](lean/Pythagorean.lean), `Pythagorean.classicalABC_iff`):
   Integer `abc` remains equivalent when further restricting to coprime $u > v > 0$ with $3 \mid v$ and **$u, v, u - v$ all perfect squares** (so $u = X^2, v = Y^2, u - v = Z^2$ form a primitive Pythagorean triple), setting $S = v(2u+v)$, $T = (u-v)(u+v)$, $W = S + T$, and requiring
   $$W^2 \le K_\varepsilon \cdot \operatorname{rad}(STW)^{1+\varepsilon}.$$

3. **Moving squarefree kernel on the cubic cofactor** ([`lean/TriangleKernel.lean`](lean/TriangleKernel.lean), `TriangleKernel.classicalABC_iff`):
   With $u = X^2$, $v = Y^2$, $u - v = Z^2$, $3 \mid v$, and $F = (u+v)(2u+v)(u+2v)$, let $\operatorname{sf}(F)$ be the squarefree (odd-valuation) kernel of $F$. Integer `abc` is equivalent to
   $$(S + T)^2 \le C_\varepsilon \Bigl[\operatorname{rad}(XYZ)\sqrt{F\,\operatorname{sf}(F)}\Bigr]^{1+\varepsilon}.$$

---

## All Lean 4 Kernel-Verified Formulations

Every theorem below depends solely on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

| # | Formulation | Mathematical Target (uniform $\forall \varepsilon > 0, \exists C_\varepsilon$) | Lean Module & Theorem | Notes |
|---|---|---|---|---|
| 1 | **120-degree triangles `(u, v)`** | Coprime $u, v > 0$ with $u^2+uv+v^2=\square$: $(u+v)^2 \le K \operatorname{rad}(uv(u+v))^{1+\varepsilon}$ | [`lean/Equivalence.lean`](lean/Equivalence.lean) `Triangle.classicalABC_iff` | [`01-uv-120-degree-triangles.md`](proofs/01-uv-120-degree-triangles.md) |
| 2 | **120-degree triangles with 3 square factors** | Coprime $u>v>0$, $3\mid v$, $u,v,u-v$ squares, $S=v(2u+v)$, $T=(u-v)(u+v)$, $W=S+T$: $W^2 \le K \operatorname{rad}(STW)^{1+\varepsilon}$ | [`lean/Pythagorean.lean`](lean/Pythagorean.lean) `Pythagorean.classicalABC_iff` | [`01-uv-120-degree-triangles.md`](proofs/01-uv-120-degree-triangles.md) |
| 3 | **120-degree triangle moving kernel** | Same $(X,Y,Z)$, $F=(u+v)(2u+v)(u+2v)$: $(S+T)^2 \le C[\operatorname{rad}(XYZ)\sqrt{F\,\operatorname{sf}(F)}]^{1+\varepsilon}$ | [`lean/TriangleKernel.lean`](lean/TriangleKernel.lean) `TriangleKernel.classicalABC_iff` | [`01-uv-120-degree-triangles.md`](proofs/01-uv-120-degree-triangles.md) |
| 4 | **Pythagorean right triangles** | Primitive $x^2+y^2=z^2$: $z^2 \le C \operatorname{rad}(xyz)^{1+\varepsilon}$ (plus endpoint $\varepsilon=0$ fails) | [`lean/PythagoreanABC.lean`](lean/PythagoreanABC.lean) `classicalABC_iff_squareTripleABC` | [`02-pythagorean-and-doubled-triangles.md`](proofs/02-pythagorean-and-doubled-triangles.md) |
| 5 | **Odd-leg cusp triangles $\leftrightarrow$ consecutive `abc`** | Primitive $(u, (u^2-1)/2, (u^2+1)/2)$ bound $\iff$ `abc` on $a+1=c$ | [`lean/CuspConsecutiveABC.lean`](lean/CuspConsecutiveABC.lean) `cuspABC_iff_consecutiveABC` | — |
| 6 | **Sparse two-entry radical filter (sufficient)** | Only sources with $\min(r_ar_b, r_ar_c, r_br_c)^{3(1+\varepsilon)} \le c^2$ under Euclid transfer | [`lean/TransferPairs.lean`](lean/TransferPairs.lean) `classicalABC_of_sparseTransfer` | [`02-pythagorean-and-doubled-triangles.md`](proofs/02-pythagorean-and-doubled-triangles.md) |
| 7 | **$j$-fold doubled Pythagorean triangles** | For any fixed $j \ge 0$, `abc` restricted to $j$-fold congruent-number doubles of primitive right triangles | [`lean/DeepTransfer.lean`](lean/DeepTransfer.lean) `classicalABC_iff_image` | [`02-pythagorean-and-doubled-triangles.md`](proofs/02-pythagorean-and-doubled-triangles.md) |
| 8 | **Fixed logarithmic balance threshold** | For any fixed $m \ge 2$, primitive $X+Y=Z$ with $X^m, Y^m \ge Z^{m-1}$ | [`lean/BalancedPower.lean`](lean/BalancedPower.lean) `balanced_iff_integer` | [`04-square-cube-and-cubic-slices.md`](proofs/04-square-cube-and-cubic-slices.md) |
| 9 | **Square–cube family $X^2 + 3Y^2 = Z^3$** | Primitive $X^2+3Y^2=Z^3$, $35\mid Y$, $p\mid Z \Rightarrow p\equiv 1 \pmod{72}$, $k(3Y^2)\le Z^3$ ($k\le 2^{20}$) | [`lean/CarrierABC.lean`](lean/CarrierABC.lean) `restrictedAt_iff_integer`, `restricted_iff_integer` | [`04-square-cube-and-cubic-slices.md`](proofs/04-square-cube-and-cubic-slices.md) |
| 10 | **Odd-power positive sums** | For any odd $m \ge 1$, primitive $x^m + y^m = z$ | [`lean/OddSumTransfer.lean`](lean/OddSumTransfer.lean) `classicalABC_iff_positiveSum` | [`05-newton-step-and-odd-sums.md`](proofs/05-newton-step-and-odd-sums.md) |
| 11 | **Fixed binary sextic & four-point form** | Primitive $(u,v)$ off $0,\infty,\pm 1$, $F=uv(u-v)(u+v)(u^2+v^2)$: $\max(|u|,|v|)^4 \le K \operatorname{rad}(|F|)^{1+\delta}$ | [`lean/QuarticForm.lean`](lean/QuarticForm.lean) `classicalABC_iff_form`, `classicalABC_iff_fourPoint` | [`03-fixed-binary-forms-and-sextics.md`](proofs/03-fixed-binary-forms-and-sextics.md) |
| 12 | **Six rational linear factors ($G_2$ root system)** | Coprime $v,t>0$, $F=vt(v+t)(2v+t)(3v+t)(3v+2t)$: $E(F) \le C\,vt\,(2v+t)^\varepsilon$ | [`lean/SplitABC.lean`](lean/SplitABC.lean) `integerABC_iff_sextic`, `integerABC_iff_logSextic` | [`03-fixed-binary-forms-and-sextics.md`](proofs/03-fixed-binary-forms-and-sextics.md) |
| 13 | **Four interior linear factors** | $U=(v+t)(2v+t)(3v+t)(3v+2t)$: $E(U) \le C \operatorname{rad}(vt)(2v+t)^\varepsilon$ | [`lean/InteriorABC.lean`](lean/InteriorABC.lean) `integerABC_iff_interior`, `integerABC_iff_excess` | [`03-fixed-binary-forms-and-sextics.md`](proofs/03-fixed-binary-forms-and-sextics.md) |
| 14 | **Three neighboring sums (Farey star)** | $J(r,s)=(r+s)/\operatorname{rad}(rs(r+s))$, $P(a,b)=J(a-b,b)J(a,c)J(b,c) \le B_\varepsilon c^{-2+\varepsilon}$ | [`lean/FareyStar.lean`](lean/FareyStar.lean) `integerABC_iff_neighbors` | [`03-fixed-binary-forms-and-sextics.md`](proofs/03-fixed-binary-forms-and-sextics.md) |
| 15 | **Signed four marks (for $y^2=x^3-x$)** | Primitive signed $[A:B]$ off $AB(A-B)(A+B)=0$: $\max(|A|,|B|)^2 \le K \operatorname{rad}(|AB(A^2-B^2)|)^{1+\varepsilon}$ | [`lean/TraceTwo.lean`](lean/TraceTwo.lean) `integerABC_iff_signedFourMarks` | [`07-elliptic-and-power-equivalences.md`](proofs/07-elliptic-and-power-equivalences.md) |
| 16 | **First Newton step on weighted octics** | Reduced $(U,V)$ from $(7(c^8-a^8), 8ac^7)$, $S = \lfloor\sqrt{C/B^2}\rfloor$ on $W(x,y)=x^8+7y^8$: $SH \le K\operatorname{rad}(UV)H^\eta$ | [`lean/Forward.lean`](lean/Forward.lean) `classicalABC_iff_firstStep` | [`05-newton-step-and-odd-sums.md`](proofs/05-newton-step-and-odd-sums.md) |
| 17 | **Binary cubic square slice $4X^3 - Y^3 = Z^2$** | Primitive $X>Y>0$ with $4X^3-Y^3=Z^2$: $XZ \le K \operatorname{rad}(XY(X-Y)) X^\varepsilon$ | [`lean/SquareSlice.lean`](lean/SquareSlice.lean) `SquareSlice.classicalABC_iff` | [`04-square-cube-and-cubic-slices.md`](proofs/04-square-cube-and-cubic-slices.md) |
| 18 | **Square slice with rational 2-torsion** | Same $4x^3-y^3=z^2$ with an integral root of $r^3 - 3xr + z = 0$ | [`lean/Transfer.lean`](lean/Transfer.lean) `RationalSlice.Transfer.classicalABC_iff` | [`04-square-cube-and-cubic-slices.md`](proofs/04-square-cube-and-cubic-slices.md) |
| 19 | **Fourth powers with primes $\equiv 1 \pmod{36}$** | Primitive $U+V=W$ with $V=\square$, $W=\square^4$, every prime $p\mid W$ satisfying $p\equiv 1\pmod{36}$ | [`lean/Restricted.lean`](lean/Restricted.lean) `Restricted.classicalABC_iff` | [`04-square-cube-and-cubic-slices.md`](proofs/04-square-cube-and-cubic-slices.md) |
| 20 | **Single split-factor budget** | Primitive $a+b=c$, $Q(c,a)=c^2+ca+a^2$: $c^3 \le K[\operatorname{rad}(abc)\operatorname{rad}(Q(c,a))]^{1+\varepsilon}$ | [`lean/Budget.lean`](lean/Budget.lean) `SourceBudget.classicalABC_iff` | [`04-square-cube-and-cubic-slices.md`](proofs/04-square-cube-and-cubic-slices.md) |

*(Additional Lean algebraic certificates supporting the written cyclic four-isogeny criterion are included in [`lean/SeedDenominator.lean`](lean/SeedDenominator.lean) and [`lean/IsogenyDenominator.lean`](lean/IsogenyDenominator.lean).)*

---

## Standalone Supporting Theorems (Round 135 Refinements, Modular-Degree Benchmark & Bennett–Skinner Frey Curve)

Fourteen additional kernel-verified Lean 4 modules (see [`proofs/08-round135-improvements-and-qcurve.md`](proofs/08-round135-improvements-and-qcurve.md) and [`proofs/09-quartic-twist-and-bennett-skinner-frey.md`](proofs/09-quartic-twist-and-bennett-skinner-frey.md)):

| Module | Certified Theorems | Role |
|---|---|---|
| [`lean/RebalancedGlobalCount.lean`](lean/RebalancedGlobalCount.lean) | `product_bound_half`, `rebalanced_dichotomy`, `four_triple_primitive_additions` | Upgrades the all-height weighted-radical count from $T^{3/5}(1+\log T)^B$ to $T^{3/5}\exp(-c_1 \log T / \log\log\log T)$ and proves critical convergence at $u = 3/5$. |
| [`lean/HeightLowerBoundED.lean`](lean/HeightLowerBoundED.lean) | `squarefree_dvd_of_isSquare_mul`, `height_lower_bound`, `two_isogeny_to_congruent_number` | Elementary $D \le 2\max(m,n)^4$ height lower bound on $E_D: Y^2 = X^3 + D^2 X$ + exact 2-isogeny to $E'_d: Y^2 = X^3 - d^2 X$, eliminating the Uniform-Mordell log exponent $b$ on prime-power rows for all $k \ge 1$. |
| [`lean/BalancedPadicLattice.lean`](lean/BalancedPadicLattice.lean) | `balanced_level_lower_bound` | Elementary balanced 2D $p$-adic lattice theorem ($\lambda_1(\Lambda_{e^*}) \ge p^{-1} p^{e^*/2}$ infinitely often), improving the fixed-kernel $D=626$ counterfamily from $r^4/\sqrt{\log r}$ to $r^4/\log r$. |
| [`lean/MordellQCurve.lean`](lean/MordellQCurve.lean) | `discriminant_eq`, `j_invariant_eq`, `q_curve_isomorphism` | Unramified-at-$p$ Mordell $\mathbb{Q}$-curve $E_1 / \mathbb{Q}(\sqrt{D})$ for $c^2 W^6 + 1 = DY^2$ with constant discriminant $-1728 c^4$ and integral $j$-invariant $-1728(cW^3)^2$. |
| [`lean/BennettSkinnerFrey.lean`](lean/BennettSkinnerFrey.lean) | `bs_c4`, `bs_discriminant`, `bs_j_invariant`, `bs_no_extra_two_torsion`, `odd_mazur_excluded_all_j`, `rational_threshold_nine_quarters`, `frey_two_clears_benchmark`, `surface_threshold_seven_halves` | Globally minimal $(2,2,\infty)$ Bennett–Skinner Frey curve $E_{\mathrm{BS},0}: y^2 = x^3 + 2YDx^2 + zDx$ ($N_{\mathrm{BS},0} = 96512\,d^2$, good at $3$ and all $p\mid Y$, exact 2-isogeny class of size 2 via 3 primes $\{7,17,257\}$), relaxing the conditional benchmark thresholds to $\theta_0 < 9/4$ directly over $\mathbb{Q}$ (clearing Frey's $\theta_0 = 2$) and $\theta < 7/2$ on $J_{\ker\chi^2}(96512\,d)$. |
| [`lean/BenchmarkDescent.lean`](lean/BenchmarkDescent.lean) | `twist_coefficients`, `rationalModel_discriminant`, `exceptional_prime_bounds_kernel` | Rational twist $E_0 / \mathbb{Q}$ of $E_1$ and the benchmark kernel bound $p^2 \mid 169x^2+1,\, p^4 \ge x^3 \implies D^2 \le 170^2 x$. |
| [`lean/QuarticBenchmark.lean`](lean/QuarticBenchmark.lean) | `controls_repeat`, `three_certificates`, `strict_threshold`, `correspondence_divisibility` | Saturation certificates, exact $13/6$ surface modular-exponent threshold, and translation divisibility on the progression $b = 227 + 256j$. |
| [`lean/IsogenySieve.lean`](lean/IsogenySieve.lean) | `all_indices` | Eight-prime Mazur isogeny exclusion ruling out all rational prime isogenies of $E_0$ for every $j \ge 0$. |
| [`lean/PellIndex.lean`](lean/PellIndex.lean) | `congruence`, `strict_lower`, `supported_index_mod_four`, `finite_obstruction` | Elementary proof that $U + Y\sqrt D$ is the fundamental unit of $\mathbb{Z}[\sqrt D]$ (index 1) for every $U = 13^a 29^b$. |
| [`lean/DescentAlgebra.lean`](lean/DescentAlgebra.lean) | `gaussian_commutant`, `dihedral_commutant`, `symmetric_gaussian_scalar`, `twisting_adjoint` | Commutant and adjoint-twist invariance certificates ($V_\ell(\operatorname{Res} E_1)$ has commutant $\mathbb{Q}$; $\operatorname{End}_{\mathbb{Q}}(B) = \mathbb{Z}[i]$; $\operatorname{Ad}^0(\rho\otimes\chi) = \operatorname{Ad}^0(\rho)$). |
| [`lean/Exponents.lean`](lean/Exponents.lean) | `stable_height_bound`, `strict_threshold`, `discrepancy_bound` | Exact $19/12$ rational modular-degree threshold for the cube-section curve $E_0$. |
| [`lean/Scalar.lean`](lean/Scalar.lean) | `cancel`, `scalar_optimum`, `balance_det`, `transfer` | Exact cancellation / zero-saving obstruction for rank-one and balanced scalar `TwistedLattice` lifts. |
| [`lean/LocalObstruction.lean`](lean/LocalObstruction.lean) & [`lean/PrescribedFactor.lean`](lean/PrescribedFactor.lean) | `twoDivision`, `threeDivision`, `exact_at_13`, `isolates_every_degree` | Irreducibility and Hensel-lifting certificates prescribing arbitrary Ribet–Takahashi stripping divisors on semistable families. |

Reproducible PARI/GP and Python verification scripts for the modular-degree controls (`N' = 80, 90, 110, 140`), the squarefree `N' = 905` pure-newspace global adjoint-Selmer obstruction pair, the Gauss-genus bound $2^{\omega(d)} \mid h(4D)$, and $E_{\mathrm{BS},0}$ are included in [`scripts/voice_check.gp`](scripts/voice_check.gp), [`scripts/voice_surface_controls.py`](scripts/voice_surface_controls.py), and [`scripts/voice_bs_check.gp`](scripts/voice_bs_check.gp).

---

## Additional Written Equivalences (`proofs/`)

In addition to the Lean-verified theorems above, `proofs/` collects self-contained written equivalence proofs for:

- **Sharp moving parity kernel on $r^4 + s^4$** ([`proofs/06-moving-parity-kernel-and-isogeny.md`](proofs/06-moving-parity-kernel-and-isogeny.md)): For primitive odd $r > s > 0$ prime to $3$, $J = \operatorname{rad}(rs(r-s)(r+s))$, and $K = \operatorname{sf}(r^4+s^4)$, integer `abc` is equivalent to $J K^\lambda \gg_\varepsilon r^{2+4\lambda-\varepsilon}$ for every $0 \le \lambda \le 1/2$ (and unconditionally false for every $\lambda > 1/2$).
- **Cyclic four-isogeny denominator criterion** ([`proofs/06-moving-parity-kernel-and-isogeny.md`](proofs/06-moving-parity-kernel-and-isogeny.md), with Lean denominator algebra in `IsogenyDenominator.lean`): Uniform bound $(H^4/B)(B/\operatorname{rad}(B)) \le C_\varepsilon \sqrt{d}\,H^\varepsilon$ on $E_{2d}: y^2 = x^3 + (2d)^2 x$.
- **Fixed elliptic curves over quadratic fields** ([`proofs/07-elliptic-and-power-equivalences.md`](proofs/07-elliptic-and-power-equivalences.md)): Uniform height inequality $(1-\varepsilon)\widehat h(R) \le N(R) + \tfrac{1}{2}\log D_K + C_\varepsilon$ on degree-$\le 2$ points of $y^2 = x^3 - x$ or $y^2 = x^3 + 1$.
- **Reducible slopes of the descent cubic** ([`proofs/07-elliptic-and-power-equivalences.md`](proofs/07-elliptic-and-power-equivalences.md)): $\operatorname{rad}(BC) \gg_\eta \max(A,B)^{2/3-\eta}$ on the $O(H^{2/3})$ reducible slopes.
- **Elliptically indivisible fourth-power additions** ([`proofs/07-elliptic-and-power-equivalences.md`](proofs/07-elliptic-and-power-equivalences.md)): `abc` restricted to $v^4 + (u^4 - v^4) = u^4$ ($0 < v \le u/2$) whose marked point on $Y^2 = X^3 + m^2$ is indivisible modulo torsion.
- **Simple-prime fourth-power test** ([`proofs/07-elliptic-and-power-equivalences.md`](proofs/07-elliptic-and-power-equivalences.md)): Same fourth-power family restricted to $J(X+Y) \ge X^{1/8}$, where $J(n)$ is the product of primes of exact multiplicity $1$.
- **Four consecutive terms of an arithmetic progression** ([`proofs/07-elliptic-and-power-equivalences.md`](proofs/07-elliptic-and-power-equivalences.md)): For any fixed $D \ge 1$ (e.g., $D=8$), $\operatorname{rad}(Vt(t-V)(t-2V)(t-3V)) \gg_{D,\varepsilon} t^{3-\varepsilon}$ with $V = w^D$, $t \ge 8V$, $\gcd(t,V)=1$, $J(t) \ge t^{1/4}$.
- **First eighth-power sum $t = u^8 + v^8$** ([`proofs/07-elliptic-and-power-equivalences.md`](proofs/07-elliptic-and-power-equivalences.md)): Paired test switching between $\operatorname{rad}(uv(u^8-v^8)) \gg t^{1-\varepsilon}$ when $J(t)^4 \ge t$ and $\operatorname{rad}(uvt) \gg t^{3/4-\varepsilon}$ when $J(t)^4 < t$.

---

## Reproducing the Lean Verification

Requires Lean `4.32.0` (`lean` and `leanchecker` on `PATH`) and a built checkout of `mathlib4` at commit [`81a5d257c8e410db227a6665ed08f64fea08e997`](https://github.com/leanprover-community/mathlib4/tree/81a5d257c8e410db227a6665ed08f64fea08e997):

```sh
MATHLIB_DIR=/path/to/built/mathlib4 python3 scripts/verify_all.py
```

Or via Lake (`lean-toolchain` and `lakefile.toml` are pinned to the same revisions):

```sh
lake exe cache get
lake build
```

Full compilation, `leanchecker`, and `#print axioms` output for all 55 modules is recorded in [`VERIFICATION.txt`](VERIFICATION.txt).

## License

Apache 2.0 (see [`LICENSE`](LICENSE)). `lean/Iut/Abc/Classical.lean` is from the LANA Project (Apache 2.0).
