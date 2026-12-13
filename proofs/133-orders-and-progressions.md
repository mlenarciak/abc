# Orders and progressions for prime powers

[Paper 37](../papers/orders-and-progressions.pdf) · [TeX](../papers/orders-and-progressions.tex) · [Order checks](../scripts/order_covers.py) · [Interpolation checks](../scripts/prime_sumset.py)

Let $F_n=1+169\cdot841^n$ and $g_p=\operatorname{ord}_p(841)$ for $p\mid F_n$. We give two estimates with different hypotheses.

## A second prime without a size hypothesis on the cofactor

Let $D$ be the squarefree part of $F_n$ and $\Pi=\log D$. For nonnegative integers $G,s$ with $G<(s+1)^2$, Proposition 6 gives

$$
\prod_{\substack{q\mid D\\g_q\le G}}q\le(2(841\cdot169)^s)^G.
$$

Here $q$ runs over primes. For a fixed $1\le L\le G$, two distinct pairs $0\le i,j\le s$ give equal $i+nj$ modulo $L$. The corresponding integers $841^i(-169)^{s-j}$ are distinct, but agree modulo every divisor of $F_n$ where $841^L$ is one. Multiplying the differences gives the bound.

For large $\Pi$ this leaves a prime $q\mid D$ with **both** $q\gg\Pi$ and $g_q\gg\Pi^{2/3}$, by removing the primes up to a small multiple of $\Pi$ with Chebyshev’s estimate. Now suppose $p_0^2\mid F_n$ and $p_0^4\ge29^{3n}$ for a prime $p_0$. Then $D\mid F_n/p_0^2<p_0$ for large $n$. Thus $q\ne p_0$ has odd exponent in the cofactor and cannot divide $F_r$ for $0<|r-n|<g_q$. By [Paper 21, Theorem 1](../papers/kummer-roots-and-projective-congruences.pdf) we may use $\Pi\ge(\log n)\exp(\nu\log_3 n/\log_4 n)$ for any fixed $\nu<2\log 2$ and all sufficiently large $n$. The growth conclusion uses that written estimate.

As an exact numerical check, these primes occur to exponent one and have the indicated least positive return steps in the full sequence. The examples illustrate the order calculation.

| $n$ | $q$ | $g_q$ |
| ---: | ---: | ---: |
| 227 | 613 | 153 |
| 227 | 794215501 | 30546750 |
| 483 | 6358997 | 227107 |
| 739 | 61 | 6 |

## Full prime powers with a size hypothesis

For every divisor $M\mid F_n$ with $H=\log M\ge n^\delta$, $\delta>0$ fixed, Theorem 1 gives, uniformly for $0<\lambda\le1$,

$$
    \sum_{\substack{p\mid M\\p\,g_p^{2/3}\le\lambda H}}v_p(M)\log p
                  \ll_\delta\lambda H+H^{3/4}.
$$

In particular the primes $p\le H^{2/3}$ with $g_p\le H^{1/2-\varepsilon}$ contribute $o(H)$ for every fixed $\varepsilon>0$. Theorem 5 permits removing all powers of primes up to $\log H$ from the order at a cutoff $H^{1-\varepsilon}$, and part of the powers at primes up to $(\log H)^3$. The full statements include rational and quadratic generators. For the cofactor after removing a large square this argument gives no lower bound $H\ge n^\delta$. [Note 00](00-effective-abc.md) gives a global cutoff for benchmark hits. Neither argument rules out isolated exceptional primes.

For odd $p$ fix $h=(p-1)/g_p$. Section 3 uses two sets of interpolation points. Their torus exponents differ by $g_p$ and their additive coordinates by $hg_p+1=p$. The resulting determinant estimate uses the shorter step for the exponential cost. Section 4 sums the resulting bounds over $h$. In Section 5 a further divisor $d\mid g_p$ shortens the step to $g_p/d$ at a cost in the volume. The estimates use the interpolation and valuation arguments of [Paper 30](../papers/weighted-jets-and-orders.pdf) and [Paper 32](../papers/mean-power-products.pdf).

## Verification

[SquarefreeReturn](../lean/SquarefreeReturn.lean) proves the common bound for one period and the existence of a prime of order greater than $G$ in any squarefree divisor larger than the displayed bound. [OrderCovers](../lean/OrderCovers.lean) and [PrimeSumset](../lean/PrimeSumset.lean) cover partial summation, the size of the triple sumset, the paired steps, local truncations and the sum over $h$. The asymptotic and interpolation arguments are written proofs for independent review.

The two scripts check 19,712 small relations, 5,418 composite prefixes, the four exact orders above, 32 finite matrix ranks, 188 quadratic examples at split or inert primes and 11,740 local expansions, among other checks.
