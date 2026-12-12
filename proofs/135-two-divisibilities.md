# Two divisibilities at moving square divisors

[Paper 39](../papers/two-divisibilities.pdf) · [TeX](../papers/two-divisibilities.tex) · [Lean lemmas](../lean/TwoDivisibilities.lean) · [Exact checks](../scripts/two_divisibilities.py)

Let $B=1+169\cdot29^{2n}$, $p^2\mid B$, $p\ge29^{3n/4}$, and $Q$ be any positive divisor of $B-1$. There is no primality assumption on $p$. For **fixed nonzero** integers $a,b,c,d$ with $cQ\ne d$, put $D=\gcd(ap-b,cQ-d)$. As $n\to\infty$ we obtain

$$
 D\le p^{32/45+o(1)},\qquad \frac{|ap-b|}{D}\ge 29^{(13/60-o(1))n}.
$$

The estimate is uniform in $p,Q$ and ineffective. It improves [Paper 36](../papers/signed-neighbors-of-square-divisors.pdf) in the full range of $Q$. For $v_{29}(Q)\le n$, [Paper 38](../papers/midpoint-index.pdf) gives the stronger exponent $1/4$ and explicit constants. These bounds restrict possible residues. They leave the existence of infinitely many large square divisors open.

## Why the equality case matters

Absorb the $13$-part of $Q$ into $c$. Along a putative counterexample sequence, let $s,q,w$ be the limiting logarithms of $p,Q,D$ in base $29^{n/8}$. A complementary divisibility and [the squareclass argument in Note 104, Section 11](104-powers-at-separated-scales.md#11-sparse-representatives-of-a-benchmark-squareclass) give $q+w\le16$. For the signed shift with $Q-1$ there is an exact alternative in Proposition 5. For every $n\ge1$ and every proper divisor $V$ of $B-1$, the product $B(1+V)$ is nonsquare.

The proof represents the powers of $29$ by independent Laurent variables after separating coefficients of small height. We impose both $p^2\mid B$ and the shift by $b/a$ in an interpolation argument.

* When $p$ satisfies no algebraic relation over the resulting rational function field, the [Subspace Theorem, Bilu's Theorem 2.5](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=7) yields $s^2/8+w^2/q\le s$. This contradicts $s\ge6$ and $w>32s/45$.
* In the algebraic case, [Siegel's theorem, as in Alvanos, Bilu and Poulakis, Theorem 1.1](https://arxiv.org/pdf/0907.2097#page=2) handles a fixed one-variable curve. In the remaining cases the orders $r,b_*$ at two irreducibles satisfy $16r=Ns$, $qb_*\ge wN$, $qb_*(b_*-1)\le16r(N-2r)$, where $N$ is the degree of the minimal polynomial. Integrality forces $b_*=r$. For two variables this requires more roots at a common specialization than the degree permits.
* For one variable with a moving coefficient, set $T=X^{2k}$. At the limiting parameter the polynomial can actually be $(Y^2-1-T)^r$. Section 7 compares its constant and linear coefficients in the parameter and proves this limiting solution cannot extend to first order.

## Verification

The Lean file proves the common-radicand statement of Proposition 5, the complementary divisibility, the scalar contradiction in the free case, equality of the two integer indices and the weight comparisons for specialization. The interpolation, the geometric steps and the full theorem are written proofs.

The script tests 9,350 squareclass pairs, 18,374 complementary divisibilities and 152,525 multiplicity triples. It also checks the scaled polynomial conditions for 24 parameter choices by exact column reduction modulo $1009$. At parameter zero a control matrix loses one rank. These are checks on the mechanism, with no numerical cutoff inferred for Theorem 1.
