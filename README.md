# Alternate Formulations of the Integer abc Conjecture and Their Equivalence Proofs

A self-contained collection of **Lean 4 kernel-verified** and written equivalence proofs relating the classical integer `abc` conjecture (`Iut.ClassicalABC` / `Iut.ClassicalABCInt`) to specialized Diophantine, geometric, binary-form, and elliptic-curve formulations — including the **120-degree triangle `(u, v)` formulation** and its three-square and moving-squarefree-kernel refinements.

The Lean sources use the repository modules and Mathlib at commit `81a5d257c8e410db227a6665ed08f64fea08e997` with Lean 4.32.0. They compile with `-DwarningAsError=true` and replay with `leanchecker`. The catalog contains no proof placeholders or project axioms. [Kernel verification](VERIFICATION.txt)

**Open problems.** The Mordell benchmark and the general integer abc conjecture both remain open. On the benchmark, a pointwise modular-degree upper bound with a fixed exponent below $11/4$ would suffice. The same benchmark would follow from a uniform bound below exponent $7/8$ on the largest coefficient of a specified primitive supersingular vector. For signed integer abc, Lean proves equivalence to finiteness of the pairs in row 21 at every positive exponent loss. That finiteness remains open. A separate signed deduction assumes the LANA Project’s Corollary 3.12 variant. [Benchmark and degree transfer](proofs/09-quartic-twist-and-bennett-skinner-frey.md) · [Integer proof and both open premises](proofs/15-integer-abc-and-finite-exceptions.md)

---

## Moving primes in integer abc

At exponent loss $1/16$, the number of exceptional pairs through height $H$ is $O_\eta(H^{31/24+\eta})$, allowing every prime factor to vary. Two quadratic-residue tests rule out entire quartic kernels at every height. For a fixed set of $k$ pairwise quadratic-residue primes, exactly $(5/8)^k$ of the eligible last primes pass both tests. An additional test relates two pairs of the same kernel at primes dividing the determinant of their slopes. [Counting proof and verified exception](proofs/20-counting-moving-primes.md) · [Kernel obstructions, eligibility and auxiliary primes](proofs/21-moving-kernel-descent.md)

For the represented kernel $D=3026$, both 41 and 113 occur individually in the square part of the quartic, and their product is impossible at every height. There is also pointwise finiteness on a fixed squareclass of the four linear factors when their moving prime powers satisfy the stated multiplicity condition. [Square-factor exclusions and finiteness theorem](proofs/22-primes-of-the-quartic-square-factor.md)

Every odd elliptic multiple of index $n\ge3$ has a prime in its quartic square factor that occurs there for the first time. No such prime divides a linear factor anywhere on the same odd orbit. For the linear factors, all multiplicity gained after a prime's first appearance contributes a factor dividing $n$. Every prime $q\equiv3\bmod8$ reaches a linear factor by odd index $(q+1)/4$. [First primes in the quartic](proofs/23-first-primes-on-odd-multiples.md) · [First primes in the linear factors](proofs/24-first-linear-primes.md)

As the starting pair varies, the primes that can first hit the sum at index three have natural density $5/16$. Any finite list from that set can occur together with prescribed valuations. For every fixed cutoff, all but finitely many starting pairs have a distinct new prime above it, of odd valuation, on each of the four marks at index three. [Construction and four-prime theorem](proofs/25-prescribed-linear-powers.md)

On a specific $11$-adic branch, integer abc requires the square part $h$ in $a^4+b^4=Dh^2$ to satisfy $h=H^{o(1)}$ at depth $11^e\gg H^2$, where $D$ is squarefree and $H=\max(a,b)$. Every point in the window $11^e\ge H^2/256$ is primitive modulo rational torsion at every rank. At the shallower depth $H^{2-\delta+o(1)}$, for every fixed $0<\delta<2$, a new prime can contribute $H^{\delta/2+o(1)}$ to $h$ on every row of an infinite sequence. [Primitivity theorem and open square-part bound](proofs/25-prescribed-linear-powers.md#every-point-in-the-searched-endpoint-window-is-primitive)

On the same branch, two distinct endpoint points on a fixed kernel with heights $a_1\le a_2\le a_1^{3/2-\eta}$ generate a saturated rank-two lattice for every fixed $0<\eta<1/2$ and all sufficiently large $a_1$. For any represented $D$, at most $\operatorname{rank}(E_D)+1$ primes of size $O(\log^2(2D))$ distinguish all rational classes modulo 2. They may all be taken $1\bmod8$ with the single allowed exception 5. [Saturation theorem](proofs/25-prescribed-linear-powers.md#two-primitive-rows-on-the-same-squarefree-kernel) · [Small-prime detection](proofs/25-prescribed-linear-powers.md#detecting-rational-classes-modulo-2-at-small-primes)

For the integer quartic, the two descent equations, Tunnell's criterion and the condition at 3 leave 878 of 24,913 candidate kernels through one million. A family of actual solutions attains the $X^2/Y$ term of the upper count when $Y\asymp X^{16/9}$. Smith's rank moments save a logarithmic factor in the $X^{4/3}$ term. [Kernel sieve and lower bound](proofs/35-quartic-kernel-sieve.md) · [Large-square-factor upper bound](proofs/38-large-quartic-square-factors.md)

For fixed benchmark seeds, at least a constant times $U/\sqrt{\log U}$ common inert shifts through $U$ have exact valuation increment $2\omega(u)$ for the normalized product of central values, using Burungale–Tian v2. On the separate CM quartic curves there are all-rank bounds at each fixed odd prime. The product of the 3-Selmer sizes at $d$ and the squarefree part of $3d$ is $\ll_\epsilon d^{4/3+\epsilon}$, so at least one has size $\ll_\epsilon d^{2/3+\epsilon}$. [Exact twist valuations](proofs/36-common-twist-tamagawa-valuations.md) · [Odd torsion bounds](proofs/37-cm-odd-selmer-bounds.md) · [Paired 3-Selmer bound and the example $(41,123)$](proofs/39-paired-three-selmer-groups.md)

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
| 21 | **Finite exceptional pairs for the moving quartic kernel** | For each $\varepsilon>0$, only finitely many coprime odd $0<s<r$ with $3\nmid rs$ satisfy $\operatorname{rad}(rs(r-s)(r+s))\sqrt{\operatorname{sf}(r^4+s^4)}<r^{4-\varepsilon}$. | [WeightedEndpoint](lean/WeightedEndpoint.lean) `WeightedABC.integerABC_iff_finite` | [Proof, example and open premise](proofs/15-integer-abc-and-finite-exceptions.md) |

*(Additional Lean algebraic certificates supporting the written cyclic four-isogeny criterion are included in [`lean/SeedDenominator.lean`](lean/SeedDenominator.lean) and [`lean/IsogenyDenominator.lean`](lean/IsogenyDenominator.lean).)*

---

## Modular degrees, congruences and the Mordell benchmark

Here $x=29^{227+256j}$ and $169x^2+1=DY^2$ with $D=2d$ squarefree. An exceptional prime has $p^2\mid169x^2+1$ and $p^4\ge x^3$, which forces $D^2\le170^2x$. The thresholds refer to uniform upper bounds with a **strict** saving in the indicated exponent.

| Rational elliptic target | Conductor | Sufficient exponent for its optimal modular degree | Consequence of exponent $2+o(1)$ |
|---|---|---:|---|
| Rational Mordell twist $E_0$ | $L_t d^2$ | $19/12$ | Insufficient in this comparison |
| Quadratic twist $E_0^{(d)}$ | $L_t d^2$ | $25/12$ | $D\ge x^{2/3-o(1)}$ |
| Rational Frey curve $B$ | $96512d^2$ | $9/4$ | $D\ge x^{2/3-o(1)}$ |
| Quadratic twist $B^{(d)}$ | $96512d^2$ | $11/4$ | $D\ge x^{2-o(1)}$ |

The final column assumes the indicated upper bound for **these additive families**. The strong cofactor conclusion is specific to this progression. The separate quartic surface has level $L_t d$ and threshold $13/6$ on its polarization scalar. The restriction of scalars of $E_1$ has rational endomorphism algebra $\mathbf Q$. [Rational threshold proofs](proofs/09-quartic-twist-and-bennett-skinner-frey.md) · [Mordell and surface comparison](proofs/14-mordell-quartic.md)

| Result | Evidence |
|---|---|
| At the two multiplicative primes 13 and 29, $v_\ell(\delta_{1,N})-v_\ell(\delta_{377,256d^2})=v_\ell(b)$ for every odd prime $\ell$, with $b/8\le\delta_{1,N}/\delta_{377,256d^2}\le16b$. | [Written proof using Pastén’s component formula](proofs/09-quartic-twist-and-bennett-skinner-frey.md) · [Lean point counts and valuation transfer](lean/ShimuraDegree.lean) |
| The same-level twist preserves the full congruence exponent. Coprime oldform embeddings preserve divisibility of the original projection denominator. | [Proofs and ten independently computed exponents](proofs/10-projectors-and-twists.md) · [Lean clearing lemma](lean/OldPacket.lean) |
| The prime 797 occurs in a prime-conductor example with trivial component group. A separate positive-density semistable family has degree $N^{7/6+o(1)}$ and unbounded 2-adic divisibility. | [Proofs and exact degree data](proofs/11-semistable-degree.md) |
| For every $U=13^a29^b$, the unit $U+Y\sqrt D$ determined by $U^2+1=DY^2$ is fundamental. | [Written proof](proofs/12-supported-pell-units.md) · [Lean recurrence and finite obstruction](lean/PellIndex.lean) |
| A first mirror value of 29-adic valuation one forces a simple zero at distance $29^{2-b-v_{29}(h_K)}$ from one for $b\ge3$. At $b=3$ its residue is $204\bmod841$. The relative minus 29-class group in cyclotomic layer $n$ is cyclic of order $29^{n+1}$ for every $n\ge0$. | [Zero criterion, class groups and finite character sums](proofs/40-first-mirror-depth.md) |
| Every exceptional prime satisfies $17v_{29}(p\pm1)\le4b+25$ for both signs. Its ring class groups of conductor $p^n$ stabilize at $n=1$. | [Effective neighbor and cofactor bounds](proofs/42-four-seventeenths-cutoff.md) · [Ring class groups and regulator threshold](proofs/41-moving-prime-ring-class.md) |
| For every fixed $\varepsilon>0$, the 29-part of $p^{28}-1$ is $O_\varepsilon(x^{3/16+\varepsilon})$. This written bound covers all nonzero residues modulo 29. Each of the four Gaussian unit shifts has norm with 29-part at most $1027x^{3/8}$, with an explicit Lean certificate. | [Fixed-polynomial theorem and its hypotheses](proofs/46-fixed-polynomial-cutoff.md) · [Shifted Gaussian norms](proofs/44-shifted-gaussian-norms.md) |
| For any fixed finite set of primes containing 13 and 29, the small-cofactor directions modulo the Gaussian prime square lie on explicit odd powers. The least multiplier norm is $(1+169x^2)/p^2$. A separate Pell-unit argument bounds how small a Gaussian coordinate can be on each direction. | [Classification and equal-norm separation](proofs/43-prime-square-directions.md) · [Quartic, quintic and odd-degree bounds](proofs/45-gaussian-pell-forms.md) |
| For an odd prime $\ell$ prime to the Tamagawa factors away from $\ell$, the Selmer cup gives a class in a localized quadratic class group. A split prime at 5 distinguishes ramification over the ground field from ramification over the torsion field. A separate CM example gives a degree-$3^{12}$ extension of its joint torsion field unramified away from 3. | [Local counterexample, CM construction and period estimates](proofs/47-two-twist-local-controls.md) |
| Fix a digit limit $r$ and $C,\delta>0$. For sufficiently large $b$, a positive $A\le x^C$ with at most $r$ nonzero base-29 digits and $\gcd(A,F_b)\ge x^\delta$ must be divisible by the entire $F_b=1+169x^2$. For $r\ge3$ the first such integer without a size limit is $F_b$ whenever $F_b\ge x^\delta$. | [Sparse multiples and the gcd theorem](proofs/49-sparse-multiples-of-exceptional-primes.md) |
| The largest prime dividing the squarefree kernel $D$ of $F_b$ satisfies $P^+(D)\gg\log b\,\log\log\log b$. Across $t$ exceptional rows in a dyadic block their cofactor squareclasses have rank $\gg\sqrt t$. | [Prime divisors of an individual row](proofs/48-primes-in-a-single-cofactor.md) · [Squareclasses and common divisors across rows](proofs/50-squareclasses-and-common-divisors.md) |
| At every exceptional row, the period of the simple continued fraction of $\sqrt{F_b/p^2}$ is odd and at least nine. The period-seven exclusion includes all 258 cases in the final modular sieve. | [Continued-fraction proof](proofs/51-short-negative-pell-periods.md) · [Lean sieve and numerical cutoffs](lean/BenchmarkPellSevenSieve.lean) |
| Fix a digit count and a divisor $d\mid F_b$ with $d\ge x^\delta$ for fixed $\delta>0$. Signed base-29 sums with positions up to $Cb^2$ that vanish modulo $d$ also vanish modulo $F_b$ for all sufficiently large $b$. Uniformly for these divisors, $\operatorname{ord}_d(29)/b^2\to\infty$. | [Sparse positions, multiplicative orders and an explicit covering](proofs/52-quadratic-sparse-positions.md) |
| In $13x+i=\alpha\pi^2$ with $N(\pi)=p$, the first two Gaussian norms $N(w)$ giving a unit coordinate of $\alpha w^2$ are exactly $p$ and $p(4(13x)^2+1)$. On the full progression, for every $y\ge5$ a prime $q>y$, $q\equiv5\bmod8$, occurs to odd valuation on a set of lower density at least $2/(3(y-1))$. | [Exact Pell parametrization](proofs/53-gaussian-orientations-and-pell-norms.md) · [Moving primes and the real-coordinate norm conic](proofs/55-real-coordinate-norm-conic.md) |
| The interior Pell digits on an exceptional row cannot be an exact repetition. In a decomposition $B^hV\operatorname{rev}(B)^h$ the larger matrix entry of the two words is at least $16^{-1/5}x^{3/20}$. For $h\ge3$ the central word alone has height greater than $4^{-6/5}p^{2/5}$. | [Gaussian quintic and repeated blocks](proofs/53-gaussian-orientations-and-pell-norms.md#a-stronger-bound-from-the-prime-square) |
| For a Gaussian unit $\eta$, simultaneous divisibility $\pi\equiv\eta\bmod 29^k$ at both primes above 29 implies $9k\le b+7$ on the benchmark. | [Unit-shift proof and certificates](proofs/54-gaussian-unit-shifts.md) |
| Write $p=x^\theta$ and $m=(1+169x^2)/p^2$. Both distances from $m$ to its adjacent squares are at least $x^{2(1-\theta)^2/(3-\theta)-o(1)}$, uniformly for $3/4\le\theta\le1-\epsilon$ with $\epsilon>0$ fixed. | [Bounds for adjacent squares and rational approximations](proofs/57-first-pell-remainder.md) · [Lean inequalities](lean/FirstPellRemainder.lean) |
| After deleting both exterior digits of the Pell half-word, the remaining continuant exceeds $x^{1/16}/\sqrt{1300}$. At period nine with half-word $(a,b,c,d)$ this bounds $bc+1$ for arbitrary $a,d$. | [Uniform middle-continuant bound](proofs/58-middle-pell-continuant.md) · [Integral identities in Lean](lean/PellMiddleContinuant.lean) |
| Delete any two digits of the Pell half-word. The product of the three remaining continuants exceeds $p^{1/500}$ eventually. At period nine the third-largest digit exceeds $p^{1/1000}-1$. The excluded case forces a fifth-power equation incompatible with the exact trace. | [Two arbitrary digit positions and the three-digit control](proofs/61-two-varying-pell-digits.md) · [Kernel-checked identities and trace exclusion](lean/PellTwoPositions.lean) |
| In the period-nine family $(A,AF^3,AF,AF^2)$ with $F=1+AR$, each squarefree part of $A$ occurs only finitely often on the exact trace. The class 754 never occurs. The first 256 indices require a squarefree part above 10,000. | [Square completion, uniform gap between indices and finite sieve](proofs/62-squareclasses-of-period-nine-digits.md) · [Lean certificates](lean/PellTraceSquareClass.lean) |
| The first trace $T=26\cdot29^{227}$ is impossible in this two-parameter family. Every exact row has both $A,R>135{,}270{,}438$. At sufficiently large exact traces, three distinct primes outside any prescribed finite set divide $A,F,R$ respectively, and the part of $F$ outside that set is at least $T^{1/64-\varepsilon}$ with multiplicity. | [Rational parameter, proofs and local trace count](proofs/63-the-period-nine-trace.md) · [Whole-progression sieve](scripts/benchmark_trace_fibers.py) · [Lean identities and bounds](lean/PellTraceCube.lean) |
| At the second prescribed trace $T=26\cdot29^{483}$ the only integral point of this period-nine family is $(A,R)=(0,T)$. A signed height bound and 128 residue-class certificates exclude every point with two nonzero coordinates. | [Proof and certificate format](proofs/64-the-second-period-nine-trace.md) · [Standalone replay](scripts/benchmark_trace_483.py) · [Lean sampling and height theorems](lean/PellTraceInterpolation.lean) |
| At 227 and 483 the signed trace also excludes a positive period-thirteen family. The six half-word digits and the benchmark size bound force the integer part. Its prime-denominator control has a squarefree cofactor and a fundamental unit. | [Period-thirteen transfer](proofs/65-the-positive-period-thirteen-word.md) · [Lean](lean/PellThirteenWords.lean) · [Period checks](scripts/benchmark_thirteen_words.gp) |
| For either family and every fixed prime set $S$, the part of the digit outside $S$ is at least $T^{1/25-\varepsilon}$ and $\lvert1+AR\rvert^{79/81-\varepsilon}$ eventually. In the unrestricted integer at 483, every prime except 2 and 5 is new, and its 1,407-digit residual cofactor is coprime to 400,001 other progression values. | [Prime factors of the digit](proofs/66-the-prime-factors-of-the-period-nine-digit.md) · [Unrestricted integer at 483](proofs/64-the-second-period-nine-trace.md#what-is-known-about-the-unrestricted-integer-at-483) |
| At $b=227,483$ every alternating-power half-word of length $k\ge4$ is excluded, even when its initial digit, common base and integer part are free. The same holds for $k\ge6$ at $b=739$. An integral matrix identity gives the Pell unit and all Appell values at every length. | [Proof and exact fibers](proofs/67-alternating-power-pell-words.md) · [Lean word identity](lean/PellAppellWords.lean) · [Prime example outside the family](proofs/67-alternating-power-pell-words.md#what-the-size-condition-can-force-on-other-words) |
| On any long interval of $N$ benchmark rows with step prime to 5, every subset containing a fixed proportion greater than one half exhibits squareclass rank greater than $\lfloor(\log N)/16\rfloor$ on primes $q>(\log N)(\log\log N)/20$, $q\equiv13,17\pmod{20}$. The odd valuations persist after square removal. | [Distribution and precise rank bound](proofs/68-odd-valuation-primes-on-the-unrestricted-rows.md) · [First-hit transfer](proofs/68-odd-valuation-primes-on-the-unrestricted-rows.md#prescribing-an-index-class-at-a-first-hit-including-even-moduli) · [5-adic input in Lean](lean/PrimeExteriorUnits.lean) |
| At a size-qualified first hit write $U=13\cdot29^b$ and $U^2+1=2sp^2$. The full half-cofactor satisfies $s<p$, and the $p^2,p^3$ digits of $U^{p-1}\bmod p^4$ are $s,p-s$. The cofactor at 483 also gives an odd-valuation prime above $10^9$ after any qualifying square removal. | [First-hit digits and independent orders](proofs/68-odd-valuation-primes-on-the-unrestricted-rows.md#two-base-p-digits-at-any-size-qualified-hit) · [The residual cofactor at 483](proofs/68-odd-valuation-primes-on-the-unrestricted-rows.md#the-residual-cofactor-at-exponent-483) |
| Gaussian quartic and rational quadratic reciprocity leave 73 of 754 local branches on the four-digit and signed six-digit benchmark charts. At $b=739$ every signed integral trace row on these charts has $29^2\nmid (1+AR)$. | [Reciprocity proof and finite tests](proofs/69-reciprocity-on-the-trace-words.md) |
| Every fixed algebraic curve in the digits of a fixed-length half-period contains only finitely many benchmark exceptions. A repeated word anywhere in the minimal period has continuant less than $2\sqrt m$, with optimal universal coefficient. | [Digit curves](proofs/59-curves-of-pell-digits.md) · [Repeated words](proofs/60-shared-pell-words.md) |
| For any odd $M$ and index class $a$, a set of primes of natural density $1/(2M^2)$ can hit only indices $j\equiv a\pmod M$. Some such classes force an odd-valuation cofactor prime above any prescribed cutoff. | [Prime classes and first hits](proofs/55-real-coordinate-norm-conic.md#prescribing-an-odd-residue-class-before-the-first-hit) |
| The Frey curve $y^2=X(X-1)(X+(13x)^2)$ has conductor $6032\,\operatorname{rad}(F_b)$ and retains the exceptional prime as a split multiplicative fiber. A modular-degree upper bound with exponent strictly below $13/5$ on this family would imply benchmark finiteness. | [Isogenies, exact conductor and conditional degree criterion](proofs/56-frey-degree-at-the-moving-prime.md) |
| The cubic test gives a containing prime set of density $3641/24576$ on the full progression and $3641/32768$ on the Mordell cube subfamily. A prime’s occurrence to odd valuation somewhere in the progression has an exact test. | [Prime-order and valuation proofs](proofs/16-benchmark-prime-orders.md) · [Lean witness at 157](lean/OddPrimeSupport.lean) |
| The integral supersingular projector at 29 has denominator between $1/8$ and $4$ times the stripped degree. At level 575 the twist changes this denominator from 56 to 280 while both full congruence exponents are 280. Its integral matrix has Smith invariants $(1,5)$ on the saturated plane. | [Proof and coefficient histograms](proofs/17-primitive-supersingular-vector.md) · [Exact Hecke matrices and eigenvectors](scripts/brandt_575.gp) |
| At an exceptional index, its unique exceptional prime occurs for the first time and already occurs squared. One ordinary discrete logarithm and a Fermat-quotient congruence determine whether that first occurrence lifts. | [Proof and exact window](proofs/18-first-square-hit.md) · [Lean gap lemma](lean/BenchmarkSquareHit.lean) |
| Every benchmark curve admits coprime fundamental twists of opposite signs, both of analytic rank zero and with finite odd-order $\Sha$. All prime factors are $O(\log^2(2d))$ except possibly one positive-twist prime, which has a polynomial bound in $d$. When the class-group 4-rank vanishes, each twist has prime absolute value $O(\log^2(2d))$. | [Opposite-sign twists and the Gaussian pairing formula](proofs/26-opposite-sign-benchmark-twists.md) · [2-descent and two negative witnesses](proofs/19-benchmark-two-descent.md) · [PARI checks](scripts/benchmark_redei.gp) |
| Among squarefree multipliers supported on new inert primes, a fraction $1/8$ for an odd negative witness and $1/16$ for an odd positive witness pass the three residue tests and retain trivial 2-primary $\Sha$. A positive lower proportion holds uniformly as the kernel varies, at every class-group 4-rank. | [Pairing formula and counts](proofs/27-inert-twist-multipliers.md) · [Affine matrix lemmas in Lean](lean/SelmerDepth.lean) · [Arithmetic checks](scripts/benchmark_redei.gp) |
| Allowing the positive discriminant to ramify at 2 gives both signs using only rational quadratic characters. Every prime factor is $O(\log^2(2d))$, the product of the discriminants is $N^{o(1)}$ for bounded class-group 4-rank, and the 2-conductor exponent stays eight. For the even positive witness, one quarter of squarefree inert multipliers pass the two required signs. | [Even-twist descent, periods and conditional benchmark estimate](proofs/28-even-benchmark-twists.md) · [PARI controls](scripts/benchmark_redei.gp) |
| A specified abelian residue class gives split primes preserving both opposite-sign witnesses. For two distinct primes in that class, a pairing on the image of the Rédei matrix decides simultaneous preservation independently of their mutual Legendre symbol. At $b=1$ the relative fraction of passing pairs is $5/8$. | [Split-prime criterion and ordinary 2-descent controls](proofs/29-split-prime-twists.md) · [Lean determinant identity](lean/SelmerDepth.lean) |
| Among products of three distinct split primes in that coset, exactly half preserve both 2-Selmer groups in the limit. The exact fraction exceeds $0.4194$ after averaging over the residue vectors. At the stated polynomial scales the count also holds as the number of prime factors grows with the kernel. | [Descent matrix, quadratic large sieve and ranges](proofs/32-many-split-prime-twists.md) · [Matrix enumeration and ordinary descents](scripts/split_prime_laplacian.py) |
| Independent residue restrictions retain $9/16$ of the candidate pairs at $b=1$ and raise the passing fraction inside that set to $7/9$. At growing rank they improve the overlap margin from order $1/h$ to order $1/\sqrt h$ at positive density. | [Construction, exact character cost and scope](proofs/33-independent-split-prime-sets.md) |
| The product of the two elliptic $L$-functions is a quadratic base change. Its relative conductor norm is $(Nu^2/8)^2$, and the absolute conductor is $(NQu^2/8)^2$. Ideal norms give a coefficient bound saving two logarithmic powers for the fixed-field majorant. | [Conductor, coefficient bound and proof](proofs/34-quadratic-base-change.md) · [PARI checks](scripts/benchmark_base_change.gp) |
| The positive weight $2^{\omega(u)}$ on all inert-supported integers has a signed Euler product equal to a quotient of two Dirichlet $L$-functions. A product-moment estimate transfers to a genuine squarefree twist at a subpower cost. | [Euler products, conductor ratios and the open moment estimate](proofs/30-inert-euler-factors.md) · [Exact modular-symbol check](scripts/inert_euler_factors.gp) |
| For every odd $p$ on the benchmark progression, the Galois image on the $p$-adic Tate module is full. Descent in degree $p^2-1$ gives a period-independent bound on the dimension of the subgroup of the Tate–Shafarevich group killed by $p$. Bounding its full odd order remains open. | [Integral image, descent bound and hypotheses for full primary groups](proofs/31-odd-selmer-torsion-field.md) |

The earlier supporting results include the squarefree height inequality on $E_D$, the balanced $p$-adic lattice estimate, the counting argument using a minimizing subset, and the original Mordell model identities. [Supporting proofs and their Lean components](proofs/08-round135-improvements-and-qcurve.md)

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

## Reproducing the verification

Use Python 3.11 or later, Lean `4.32.0` (`lean` and `leanchecker` on `PATH`) and a built checkout of `mathlib4` at commit [`81a5d257c8e410db227a6665ed08f64fea08e997`](https://github.com/leanprover-community/mathlib4/tree/81a5d257c8e410db227a6665ed08f64fea08e997).

```sh
MATHLIB_DIR=/path/to/built/mathlib4 python3 scripts/verify_all.py
```

For a Lake build, use the pinned toolchain and Mathlib dependency.

```sh
lake exe cache get
lake build
```

The verifier checks that the Lake manifest includes every source, compiles each one, and invokes `leanchecker --verbose` on each resulting module. [Kernel verification log](VERIFICATION.txt)

The arithmetic checks use PARI/GP 2.15, Python 3.11+, NumPy and a GCC- or Clang-compatible C17 compiler. Set `GP` if the executable is outside the search path.

```sh
python3 scripts/verify_arithmetic.py
```

[Arithmetic output](ARITHMETIC.txt)

## License

Apache 2.0 (see [`LICENSE`](LICENSE)). `lean/Iut/Abc/Classical.lean` is from the LANA Project (Apache 2.0).
