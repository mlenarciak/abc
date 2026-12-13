# Cubic traces and a conductor bound for elliptic curves

The [sixteen-page paper](../papers/cubic-traces-and-conductors.pdf) gives the full written proof. Its [TeX source](../papers/cubic-traces-and-conductors.tex) is self-contained. This note identifies the distinct inputs, the arithmetic at the moving prime and what the formal checks cover. The paper is a research draft for independent review.

## 1. What is bounded

For an elliptic curve over $\mathbf Q$ with conductor $N$, write
$$
     H=\log\max(2,|c_4|,|c_6|,|\Delta_E|),
$$
using a global minimal equation. The exponents in the table are for $H\ll_\epsilon N^{\alpha+\epsilon}$ for every fixed $\epsilon>0$.

| Exponent $\alpha$ | Scope | Argument in the paper |
| --- | --- | --- |
| $3/4$ | All curves | Theorems 1, 2 and 4, using lattice counts and the determinant |
| $1/2$ | Two-division field of degree less than six | Theorem 2, using the discriminant of the splitting field directly |
| $1/2+1/(2+2\sqrt e)=0.68877\ldots$ | All curves | Theorem 5 and Lemma 6, adding Burgess's character-sum bound |
| $9/14$ | All curves, with the Riemann hypothesis for real primitive Dirichlet characters as an explicit input | Corollary 7 and §6 |

For comparison [Pasten, Corollary 1.2 and (1.1)](https://arxiv.org/pdf/2609.17390#page=2) give $\log|\Delta_E|\ll N\log\log N$. The bounds in the paper still allow $|\Delta_E|$ to grow faster than every power of $N$. This method alone does not give the full Szpiro or integer abc estimates. See [Note 00](00-effective-abc.md) for the subsequent proof of integer abc.

## 2. Why the two discriminants differ

Theorem 1 works with $z\ne0,1$ in a number field $L$ of bounded degree. Let $D_L$ be the absolute discriminant and $U=100+\log D_L+\sum\log \mathrm{N}v$, summing over finite places where $z$ or $1-z$ has nonzero order. For the absolute logarithmic Weil height the paper proves
$$
     h(z)\le\sqrt{D_L}\exp(O(U\log\log U/\log U)).
$$
The implied constant depends only on the degree bound. The proof adapts [Pasten's grid and determinant, §§2–4](https://arxiv.org/pdf/2612.02284#page=2). It uses fractional ideals, archimedean boxes and a simultaneous modulus. Keeping the common factor in each row lets the proof use a shared residue even when it is a nonunit.

The cubic for the elliptic application comes from $c_6^2=c_4^3-1728\Delta_E$. After removing a common scaling use $y^2=x^3+k$ and $f(T)=T^3-3xT-2y$. Writing $\Delta=\operatorname{disc} f$ and $r=T\bmod f$, the element $\Delta/f'(r)$ has trace zero, absolute norm $|\Delta|^2$ and integral conjugates. For example its square at the root $r_1$ is $\Delta(r_2-r_3)^2$. Divide by its integral content to obtain $\omega$. Let $D$ be the absolute discriminant of the maximal order of the cubic algebra and $R$ the product of primes dividing the norm of $\omega$ but not $D$. Section 6 proves $DR\ll N$.

For $W=\log\max(2,\max_i|\omega_i|)$ the quotient $z=-\omega_2/\omega_3$ gives a first estimate of size $\sqrt{D_L}$ up to a subpower of $DR$, with $L$ now the splitting field. In the degree-six case this can cost $D^{3/2}$. The second estimate matches the residual ideals of approximants in the cubic field **before** taking the quotient of embeddings. This costs $\sqrt D$ times a residue count at one prime, up to a subpower of $DR$.

## 3. Where the large prime enters

Along a hypothetical sequence with $W>(DR)^{1/2+\eta}$ for fixed $\eta>0$, the concentration argument in §5.2 forces a single unramified prime $p\mid R$ to carry $(3+o(1))W$ of the logarithm of the norm. This follows by ruling out archimedean imbalance, grouping small prime powers in one modulus and using the second bound separately at any two large primes. The elementary residue count is at most $p+1$. The first two bounds then combine as
$$
 \min\{D^{3/2},D^{1/2}p\}\le(Dp)^{3/4}.
$$

The improvement in §§5.3–5.5 comes from multiplying the approximating ideals by many primitive ideals of norm at most $p^\delta$, $\delta<1/4$. For each fixed interpolation index the corrected pairs have distinct residues in a matched group. In the split case one uses the two primes interchanged by the transposition of the two lower-valuation embeddings. The two residues determine one another by inversion. This gives modulus norm $p^2$ at the cost of at most $p-1$ residue classes. In residue degree two a single prime gives norm $p^2$ and there are at most $p+1$ norm-one residues.

Using the real-character input, the quadratic resolvent supplies $p^{\delta-o(1)}$ usable primes by [Lamzouri, Li and Soundararajan, Lemmas 2.2–2.3](https://arxiv.org/pdf/1309.3595#page=5). Letting $\delta$ approach $1/4$ gives the comparison
$$
 \min\{D^{3/2},D^{1/2}p^{3/4}\}\le(Dp)^{9/14}.
$$
Only primitive quadratic characters appear here. The paper keeps this input visible. The separate [Dirichlet GRH formalization and verification record](https://math.mit.edu/~drew/grh/) are outside this repository's Lean build. Theorem 5 uses the classical Burgess estimate and a count of products of small degree-one prime ideals to obtain its exponent without a zero hypothesis.

## 4. Verification

* [HomogeneousTraceRows](../lean/HomogeneousTraceRows.lean) and [HomogeneousTraceDet](../lean/HomogeneousTraceDet.lean) prove the row expansion, remainder and ideal divisibility of a square minor over any commutative ring, given the low binomial rows.
* [CubicTraceTransfer](../lean/CubicTraceTransfer.lean) proves polynomial identities for the trace, norm, discriminant, double root, two-torsion polynomial and trace dual in the binary cubic application.
* [TraceIdealBounds](../lean/TraceIdealBounds.lean) checks the finite comparisons including the limiting exponents and the grid margin for $\delta<1/4$.
* [The determinant replay](../scripts/trace_determinant.py) checks 32 grids, signed floor identities, local roots and exponent arithmetic. [The PARI/GP replay](../scripts/trace_conductor.gp) checks 1,372 nonsingular models. The counts for splitting-field degrees 1, 2, 3 and 6 are 8, 154, 12 and 1,198 respectively.

The rank, height, ideal matching, prime estimates and conductor inequalities remain written arguments. In particular these checks do not certify a uniform height bound in Lean. On the [Mordell benchmark](09-quartic-twist-and-bennett-skinner-frey.md) the required comparison is logarithmic in the conductor. The positive exponents above leave that comparison unresolved.
