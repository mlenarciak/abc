# Counting large primitive triples with bounded radical

Let $N(U,T_0)$ count ordered coprime positive $a+b=c$ with
$$
           \log\operatorname{rad}(abc)\le U,\qquad \log\log c\ge T_0 ,
$$
where $U,T_0>0$. Put $Y=\sqrt{U\log U}$ for $U>1$.

The [paper](../papers/counting-large-triples.pdf) and [TeX source](../papers/counting-large-triples.tex) give a **written proof for independent review** of the uniform estimate
$$
   \log(2+N(U,T_0))\le
   (2+o(1))U\frac{\log\log U}{\log U}
            + C\frac{UY}{T_0}\qquad (U\to\infty)
$$
for an absolute constant $C$. In particular if $T_0/Y\to\infty$, the count grows more slowly than every positive power of the radical bound $\exp U$. The estimate does not bound the largest individual $c$. It concerns a tail in height, and does not settle integer abc.

## A prime shared by many triples

There are absolute $K,C'>0$ such that at $T_0\ge 2KY$, the number of these triples with $v_p(abc)\ge\exp(KY)$ is at most $\exp(C'(\log U+U/Y))$ for any given $p$. The other prime divisors may vary freely.

Fix which side contains $p$. If the other sides are $B,C$, then $(B/C)^2\equiv1\bmod p^{v_p(abc)}$. For any independent collection of $s\le\lceil U\rceil$ such ratios, [Note 124](124-simultaneous-order-product.md) charges a single $\log p$ for the residue subgroup. This and [Pasten, Theorem 1.10](https://arxiv.org/pdf/1705.09251#page=8) bound the rank by $\log p/(2Y)$ for sufficiently large $K$. A basis puts all possible prime divisors of the other sides in a common list of length $O(U^2)$. Choosing a second prime from that list allows [Beukers and Schlickewei, Theorem 1.1](https://webspace.science.uu.nl/~beuke106/s-units.pdf#page=1) to count the resulting solutions of the unit equation.

## When the primes can all change

If more than $d$ primes have large exponent, one has logarithm at most $U/(d+1)$. The previous count can be summed over these primes. For at most $d$ large exponents we need two different estimates.

1. [Paper 25, Corollary 4](../papers/prime-powers-on-two-sides.pdf#page=9) bounds $\log\log c$ as a function of $d,U$. This limits the number of lists of exponents to examine.
2. Theorem 3 of the new paper counts triples with any fixed pair of exponent vectors representing $a/c,b/c$ by Laurent monomials in $n$ varying integers. If the exponent bound is $E$ and the upper bound on the logarithms of the integers is $L\ge1024(n+1)^2+\log E$, the count with $\log c>L^{C_1n}$ is at most $E L^{C_2n^3}$. Both constants are absolute. Independent logarithmic differentials give a small prime for interpolation. In the dependent case one monomial is constant on each of a bounded number of algebraic components.

The proof takes $d$ of order the smaller of $(\log U)/\log\log U$ and $T_0/Y$ in the nontrivial range. Uniform dependence on $n=d+3$ in the second estimate is essential.

## Verification

[FixedExponentCount.lean](../lean/FixedExponentCount.lean) checks a determinant criterion from an integer factorization modulo $p^k$, the two-row minor test, arithmetic noncancellation and the dependent differential calculation. It uses [DeterminantApproximation.lean](../lean/DeterminantApproximation.lean). The [test script](../scripts/fixed_exponent_count.py) checks eight local power series examples, 1,488 dimension estimates, 8,870 prime incidences and over two million gradient tests. The geometric descent, rank application and final count remain written mathematics.
