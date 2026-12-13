# Two interpolation scales and a strict bound for abc triples

For primitive positive triples $a+b=c\to\infty$ put $H=\log c$, $T=\log H$, $\Lambda=T\log T$ and $U=\log\operatorname{rad}(abc)$. The [nine-page paper](../papers/two-interpolation-scales.pdf) and [TeX source](../papers/two-interpolation-scales.tex) give the written estimate
$$
                  \limsup \frac{\Lambda}{U}<\frac{300}{901}.
$$
This rules out equality in the earlier upper bound $1/3$ of [Note 114](114-small-radicals-large-exponents.md), including the exact equal-means case of [Note 118](118-interpolation-and-mean-exponents.md). It still allows $H$ to be much larger than $U$. The analysis starts from [Pasten’s determinant argument](https://arxiv.org/pdf/2612.02284v1#page=2) and his [valuation-product bound, Theorem 1.10](https://arxiv.org/pdf/1705.09251#page=8).

## 1. A prime dichotomy and two numerical gaps

Under the contrary assumption $\Lambda/U\to\alpha\ge300/901$, put $u_p=\Lambda v_p(abc)/H$, $v_p^*=\log p/\Lambda$. Any limiting pair $(u,v)$ satisfies
$$
 v(1-u)\le1/300,\qquad
 u\le v\xi u+\frac{\xi}{e^\xi-1}\quad(\xi>0).
$$
The second inequality is [Paper 22, Theorem 1](../papers/interpolation-and-mean-exponents.pdf) with a different normalization. The three samples $\xi=12,1,0.4$ imply that either $v<0.05$, $u\le0.001$ or $v>0.44$, $u\ge131/132$. Taking only the primes with $\log p\ge0.44\Lambda$ leaves an uncovered cost of at most $0.00765$ in the normalization of Proposition 2.

There are two cases. If the logarithms of the products of the selected primes on two sides differ by at least $0.14T$, a complete interpolation grid gives a contradiction. Otherwise take a denominator prime attaining the smallest selected exponent and use two restrictions of a common grid. The respective margins in the limiting inequalities are at least $1687/300000$ and $181/60000$.

## 2. Why a rank estimate is needed

The determinant contains polynomial rows and rows with exponential factors. To control the latter at infinity one keeps $m=K-|y|$ small. The restricted region loses polynomial rank. In fact for $j=Mqx+v\cdot y$ and $0\le j/M\le m\le N$ the nonzero polynomial
$$
                  j\prod_{a=1}^N(m-a)
$$
vanishes on every point. A joint degree condition in $m,x$ gives enough polynomial rank to estimate the deficiency. A second interpolation scale finds many independent exponential rows on a thin slice where the polynomial rank increases by very little.

A valuation gap separates the two sets of rows. The core algebraic statement applies to a matrix over any commutative ring embedded in a field. If
$$
 \begin{pmatrix} A&B\\ p^W C&D\end{pmatrix}
$$
has rank deficiency $s$ over the field, with square diagonal blocks, then $p^{Ws}$ divides $\det A\det D$ in the ring. Expand after deleting the lower left block. At least $s$ rows must be replaced for a term to survive.

## 3. What the checks prove

- [ShellInterpolation.lean](../lean/ShellInterpolation.lean) proves vanishing in the joint degree class and handles affine shifts of the second grid.
- [ShellRank.lean](../lean/ShellRank.lean) proves the block divisibility theorem.
- [ShellConstants.lean](../lean/ShellConstants.lean) verifies the prime dichotomy from the three samples and the deficit bound, the growth and rank inequalities, and the final constant comparisons.
- [Rank checks](../scripts/shell_rank_check.py) cover six small shells, six thin slices and 144 block examples attaining exact equality. [Arithmetic checks](../scripts/shell_constants.py) include 600 Taylor expansions, of which 168 have a common residue divisible by the test prime.

The determinant, the arithmetic choice of grids and the passage to the limit are written arguments for independent review. The interpolation prime is selected using [Dusart, Theorem 6.9](https://arxiv.org/pdf/1002.0442#page=9).
