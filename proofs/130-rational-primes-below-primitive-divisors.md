# Large rational primes below primitive divisors in number fields

Let $\alpha$ be a nonzero algebraic number of infinite multiplicative order. Write $P_n(\alpha)$ for the greatest **rational prime** $p$ below a prime ideal of $\mathbb Q(\alpha)$ at which $\alpha$ has residue order exactly $n$, with value $1$ if none exists. The [paper](../papers/rational-primes-below-primitive-divisors.pdf) and [TeX source](../papers/rational-primes-below-primitive-divisors.tex) give written proofs for independent review of two estimates.

**Theorem 1.** For a fixed number field $K$, simultaneously for all such $\alpha\in K$, every sufficiently large $n$ satisfies
$$
          P_n(\alpha)>n\exp\left(\frac{\log n}{104\log\log n}\right).
$$
The threshold can depend on $K$. This first argument does not use any of the interpolation theorems in this series.

**Theorem 2.** Uniformly for $\alpha$ of degree at most $d$, for $x\ge3$ and $0<\epsilon<1/2$,
$$
    \#\{n\le x:P_n(\alpha)\le n^{3/2-\epsilon}\}\ll_d x^{1-\epsilon}.
$$
Here even the field can vary. For example, for all integers $a>b>0$, the same exceptional count holds with the greatest prime factor of $a^n-b^n$ and an absolute implied constant. This concerns one base for the entire count.

For comparison see [Bilu, Gun and Hong, Remarks 1.6 and 9.1](https://arxiv.org/pdf/2108.09857#page=3) on prime ideal norms, [Hong](https://doi.org/10.1007/s40590-022-00453-4) for degree two and [Jaswal, Theorems 1.1 and 6.1](https://hexagonmath.org/pdf/2612.00638v1#page=2) for the exceptional count with a factor $\log\log x$. These comparisons refer to the displayed results in those sources. We make no claim of priority.

## What changes in the proofs

Both arguments start with the height of the primitive part from [Bilu, Gun and Hong, Propositions 8.1 and 8.2](https://arxiv.org/pdf/2108.09857#page=16). In a Galois closure, let $\sigma$ lift the Frobenius at a prime ideal $\mathfrak p$ over $p$.

* If $\alpha,\sigma\alpha$ are independent, pigeonhole gives a nonzero pair $|u|,|v|\le\sqrt n$ with $u+pv\equiv0\bmod n$. The product $\alpha^u(\sigma\alpha)^v$ is one modulo $\mathfrak p$ and its $n$-th power is one to the full primitive depth. Since $p\nmid n$ the product itself attains that depth. Choose the same pair for each lift, residue degree and class $p\bmod n$. The product formula bounds the entire group by $O_d(h(\alpha)\sqrt n)$. Summing the groups gives $h(\alpha)n^{1/2+o_d(1)}$ for the independent case, with **no upper cutoff on the prime**.
* In the dependent case raising $\alpha$ to the order of the roots of unity of the field gives a generator on which $\sigma$ acts by a sign. [Yu, Theorem 1](https://doi.org/10.1007/s11511-013-0106-x) then gives the needed saving. To keep the bound uniform in $\alpha$ we first construct a full list of independent auxiliary elements, then select a subset independent modulo the original generators.
* For the exceptional count, equation (4) uses [Paper 32](128-mean-power-products.md) with two progressions instead of an interval. A finite binomial expansion works even at ramified primes. A squarefree divisor $q$ of the residue order forces $p^f\equiv1\bmod q$ for a residue degree $f$ bounded by the degree of the Galois closure. In each allowed residue class equation (7) saves a factor $\sqrt q$. This makes the divisor expansion of $n/\varphi(n)$ summable in (8).

In particular both conclusions hold with primes required to split completely in the Galois closure if every nonidentity element there sends $\alpha$ to a multiplicatively independent conjugate. See the corollary at the end of the paper for the general restriction on the primes.

## Verification

[The short relation proof](../lean/FrobeniusShortRelation.lean) covers the pigeonhole and prime-power lifting steps. [PrimitiveProgressions](../lean/PrimitiveProgressions.lean) formalizes the two progressions, the binomial product, the ideal powers, the totient expansion, the uniform Euler product bound and the count given the divisibility estimates. [PARI/GP](../scripts/frobenius_power_products.gp) tests four number fields, including two nonabelian splitting fields. [Python](../scripts/primitive_progressions.py) tests 14,040 progression incidences, 4,900 root-class comparisons, 24 ranks and 2,640 ramified row operations. The underlying height, interpolation and analytic estimates remain written mathematics.
