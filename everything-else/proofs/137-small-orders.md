# Small orders in shifted geometric sequences

[Paper 41](../papers/small-orders.pdf) · [TeX](../papers/small-orders.tex) · [Lean lemmas](../lean/ClusterOrderMass.lean) · [Exact checks](../scripts/cluster_order_mass.py)

Let $\gamma,\eta$ be fixed multiplicatively independent nonzero rationals and $G\ge2$. For each $1\le L\le G$ choose an integer $n_L$ and a positive integer $m_L$ coprime to both numerators and denominators. Suppose the $m_L$ are pairwise coprime and

$$
  \gamma^L\equiv\gamma^{n_L}\eta\equiv1\pmod{m_L}.
$$

Then $\sum_{L\le G}\log m_L\ll G^{7/5}\log^{1/5}(2G)$. The exponent from a single short relation at each order was $3/2$ in [Paper 37, Section 6](../papers/orders-and-progressions.pdf).

## The actual cofactor

Take $D$ to be the squarefree part of $1+169\cdot841^n$ and $\Pi=\log D$. For $\Pi$ large there is a prime $q\mid D$ such that

$$
 q\gg\Pi,\qquad
 \operatorname{ord}_q(841)\gg\frac{\Pi^{5/7}}{(\log(2+\Pi))^{1/7}} .
$$

Indeed assign to $m_L$ the product of the primes dividing $D$ with order exactly $L$, and take $\gamma=841$, $\eta=-169$, $n_L=n$. No restriction on the other prime factors is needed. If $r\ne n$ and $q\mid1+169\cdot841^r$, then $|r-n|\ge\operatorname{ord}_q(841)$.

If $p^2\mid1+169\cdot841^n$ with $p\ge29^{3n/4}$, then $D$ divides the remaining cofactor, so $q$ still occurs to odd order. For sufficiently large $n$ we have $q<p$. This improves a necessary condition on the cofactor. It gives no contradiction for a single large square divisor.

## A uniform curve bound

Let $E$ be a number field of degree $d$ and $\psi:\mathbf Z^r\to(E^\times)^2$ an injective homomorphism. Suppose a nonzero complex polynomial $P(U,V)$ has degrees at most $D_1,D_2\ge1$ in the two coordinates and has no factor $U^a V^b-c$ in the Laurent ring for any primitive pair $(a,b)$ and $c\ne0$. Then for $H\ge2$,

$$
 \#\{w\in\mathbf Z^r:\|w\|_\infty\le H,\ P(\psi(w))=0\}
 \ll_{d,r} D_1D_2\log(2H).
$$

The implied constant is independent of the heights of the polynomial and generators. At a cluster of many points, complementary minors of an evaluation matrix bound height ratios at the vertices of the Newton polygon. This forces the dense parts of the set into a region of at most half the previous diameter. The exponent vectors realizing the successive diameters have distinct subset sums. That bounds the number of steps even if the generators have very different heights.

## Ideals and relation lattices

Theorem 2 extends the order bound to $K$ distinct lattices $\Lambda\subset\mathbf Z^2$ of index at most $G$, including multiple lattices with the same index. For independent $\gamma,\eta\in E^\times$ assign pairwise coprime nonzero integral ideals $m_\Lambda$ away from the support of both generators, with $\gamma^i\eta^j\equiv1\bmod m_\Lambda$ throughout $\Lambda$. Then

$$
 \sum_\Lambda\frac{\log\mathrm N m_\Lambda}{d(1+h(\gamma)+h(\eta))}
 \ll_d G^{1/2}\min\big\{G,K^{9/10}\log^{1/5}(2G)\big\}.
$$

Here $h$ is absolute logarithmic height. The rational order case uses at most $G$ lattices. The power saving need not follow from this estimate if arbitrarily many kernels occur at each order. It only counts prime powers for which both congruences hold.

## Verification

The Lean file proves the vertex and complementary determinant identities, the reference change, row divisibility, the scalar bounds and injectivity of the subset sums. The full curve count and order estimates are written proofs. The script checks 18 translated curves, 66 vertex minors, 645 kernel incidences, 375 benchmark order hits, 106 determinant changes, 426 relation lattices at 400 distinct indices and 12 subset-sum tests in varying norms.
