# Moving primes and the degrees of special fibers

[Paper 49](../papers/moving-primes-and-special-fibers.pdf) · [TeX](../papers/moving-primes-and-special-fibers.tex) · [ContactPolygon](../lean/ContactPolygon.lean) · [FiberProjection](../lean/FiberProjection.lean) · [contact_polygon.py](../scripts/contact_polygon.py)

## Testing an auxiliary equation

Write $q=29,\ x=13q^n,\ F_n=1+x^2$. Suppose $p\ge q^{\sigma n}$ is prime, $\sigma>0$ fixed, and $p^2\mid F_n$. Let $G(U,T,Y)$ be a fixed rational polynomial of positive degree $d$ in $Y$, irreducible over $\mathbf Q(U,T)$, with $G(i,0,Y)$ nonzero. Homogenize in $Y$ to degree $d$ before specializing to $(i,0)$, and let $f_*$ be the largest degree of an irreducible factor over $\mathbf Q(i)$ **including its multiplicity**. Count factors at infinity too.

**Theorem 1.** If $G(x,p,Y)$ has a rational root, then
$$
    \frac{\operatorname{ord}_p(F_n)}2\,\frac{\log_{29}p}{n}\le \frac{f_*}{d}+o(1).
$$
Thus at $p^4\ge q^{3n}$ one needs a primary factor of relative degree at least $3/4$ on any infinite sequence. For rational $\sigma$ and any fixed positive rational error in place of $o(1)$, the **number** of exceptional indices is computably bounded. The proof gives no upper bound for the last one.

For example, if $A$ is nonsquare in $\mathbf Q(U,T)$ but $A(i,0)$ is a nonzero square in $\mathbf Q(i)$, then $A(x,p)$ cannot be a square infinitely often for $p\ge q^{(1/2+\eta)n}$ with fixed $\eta>0$. The case $2p^2-1$ also has a direct elementary proof in §7.

## Composite divisors

Theorem 3 assigns each prime of $D$, $D^2\mid F_n$, to a primary factor using lifts of the coordinate idempotents of the special fiber. It gives a quadratic inequality involving all the ratios $\operatorname{ord}_\ell(F_n)/\operatorname{ord}_\ell(D)$. In the monic integral case, if $D$ has at most $r$ distinct prime factors and $G(x,D,Y)$ has a rational root, then
$$
    \frac{\log_{29}D}n\le\frac{f_1+\cdots+f_{\min(r,b)}}{d}+o(1),
$$
where $D\ge2$ and the $b$ primary degrees are ordered largest first. For example, outside finitely many indices, if $D^4\ge q^{3n}$ and $D(x^{20}+x+1)$ is the product of nine consecutive integers, then $D$ has at least seven distinct prime divisors.

The proof works in a finite free algebra over $\mathbf Q[T,W]$ with $W=U^2+1$. Each primary factor has its own set of vanishing conditions on a single polynomial. If its value is zero, a resultant reduces the problem to a finite list of fixed curves. [Paper 47](../papers/counting-power-grid-families.pdf) bounds the number of exceptions there. A second proof of qualitative finiteness uses [Corvaja and Zannier, Theorem 1](https://www.numdam.org/article/ASENS_2005_4_38_1_76_0.pdf#page=3).

Theorem 8 permits moving coefficients under both height and digit restrictions. Theorem 9 gives a computable bound on the number of exceptions in an angular inequality for Gaussian divisors, related to [Note 99](99-allocation-of-gaussian-prime-powers.md). Lean checks the rank step given the graded characteristic polynomials, the finite lattice count and degree comparisons. The Diophantine theorems are written proofs.

**Limit.** The divisibility $p^2\mid F_n$ alone does not provide a rational root of a suitable auxiliary equation. Neither benchmark nor integer abc follows.
