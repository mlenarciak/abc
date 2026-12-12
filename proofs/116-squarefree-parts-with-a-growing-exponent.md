# Squarefree parts with a growing exponent

The [paper](../papers/squarefree-parts-with-a-growing-exponent.pdf) and [TeX source](../papers/squarefree-parts-with-a-growing-exponent.tex) give a quantitative version of [Note 115](115-trinomial-covers-and-squarefree-parts.md). Write $\operatorname{sf}(m)$ for the positive squarefree integer $D$ with $m=DY^2$, and $\log_i$ for the logarithm iterated $i$ times. These are written results for independent review.

## 1. Statement

Suppose $u,v$ are coprime positive integers supported on a fixed set of primes. Put $H=\log(2\max(u,v))$. For any fixed $c<\log 2$ and sufficiently large $H$, Theorem 1 gives
$$
  \log\operatorname{sf}(|u\pm v|)\ \ge\ B_c(H),\qquad
  B_c(H)=(\log H)\exp\left(c\,\frac{\log_3 H}{\log_4 H}\right).
$$
Here the sum or difference must be nonzero. The same lower bound holds with $n$ replacing $H$ for $2^n-1$ and for the benchmark $1+169\cdot29^{2n}=D_nY_n^2$. Use a slightly larger $c$ in the theorem before changing the height parameter.

For instance choose $0<c<c'<\log 2$ and let $y=B_c(n)\log_3 n$. The [sieve in Note 48](48-primes-in-a-single-cofactor.md) gives
$$
  \sum_{\ell\mid D_n,\ \ell\le y}\log\ell
     \ll y/\log_2 y\ll B_c(n)=o(B_{c'}(n)).
$$
Hence the primes $\ell>y$ of odd valuation in any cofactor $(1+169\cdot29^{2n})/p^2$ with $p^2\mid 1+169\cdot29^{2n}$ contribute at least $(1-o(1))B_{c'}(n)$ to its logarithm, counting each prime once. The result still allows the cofactor to be below $170\cdot29^{n/2}$.

## 2. Some primes can move

Corollary 3 allows the prime support to vary when
$$
  \log\operatorname{rad}(uv)\ll(\log_2 H)^\alpha,\qquad
  \#\{\ell:\ell\mid uv\}\ll\log_3 H/\log_4 H ,
  \qquad 0\le\alpha<1.
$$
Then every $c<(1-\alpha)\log 2$ is admissible. Here and above $\ell$ denotes a prime.

Another application allows a multiplier with more prime divisors. For each sufficiently large $n$ the construction supplies an exponent $d=d(n,c)=(\log n)^{o(1)}$. For fixed $0<\delta<1$ we have
$$
  \log\operatorname{sf}(1+169\cdot29^{2n} T^d)\ge B_c(n)
  \quad\text{for every positive } T\text{ with }
  \log\operatorname{rad}(T)\le(\log n)^{1-\delta}.
$$
The exponents of the new primes are constrained by $d$. The unrestricted multiplier in Note 115 instead gives any fixed power saving with a fixed, potentially very large exponent.

## 3. What makes the growing exponent possible

Proposition 4 is independent of the trinomial construction. Let $d,H\to\infty$, let $K$ be a number field of degree at most $d$, and take $k\le d$, $k=(\log H)^{o(1)}$. Take $k$ units $Z_i$ outside rational primes of total log weight at most $R\ge1$. Suppose
$$
   dR\le(\log H)^{1-\rho},\qquad
   \sum_i h(Z_i)\ll H,\qquad
   \sum_v\max(0,\min_i(-\ell_v(1-Z_i)))\gg H/d^2 ,
$$
where $\rho>0$ is fixed. Here $h$ is the absolute logarithmic Weil height and $\ell_v$ is the logarithm with local degree divided by global degree. The last sum uses **only** places above the allowed primes and infinity. Assume no nonzero $w\in\mathbf Z^k$ with $\|w\|_\infty\le d^{100}$ has $Z^w=1$. Then
$$
                \log|\operatorname{disc} K|>\tfrac{13}{50}k\log H .
$$
This numerical coefficient leaves room for the error terms. The aim is to let $k$ increase.

The proof matches fractional ideal approximations at many places simultaneously, restricts concentrated index sets to affine subspaces with bounded lattice covolume, and uses binary addition chains for a quotient of the projected lattice. In the last determinant one translation by $w$ eliminates the exponential in a relation $F+Z^nT^y G=0$. The polynomial
$$
                 F(x+w,y)G(x,y)-Z^{B_0w} F(x,y)G(x+w,y)
$$
has less than twice the initial interpolation weight. Its leading homogeneous part forces one of the polynomials to vanish when $Z^{B_0w}\ne1$. Both row families can therefore carry derivatives in all variables, with a row count ratio below four. The proof adapts [Pasten’s interpolation lemma](https://arxiv.org/pdf/2612.02284v1#page=3) to this setting.

## 4. Verification

- [BinaryProbeRelations.lean](../lean/BinaryProbeRelations.lean) proves that the short multiplication relations along the addition chains imply the period and lift relations.
- [MixedRows.lean](../lean/MixedRows.lean) proves the polynomial elimination over integral domains with any set of variables and the joint separation conditional on three polynomial interpolation tests.
- The [finite rank tests](../scripts/trinomial_binary_grid.py) certify 943 mixed rows and 718 ordinary rows across 17 grids by modular reduction. The [PARI/GP controls](../scripts/trinomial_precision.gp) test 19 root fields, 51 finite places over 29, 46 norms, 168 archimedean roots and 86 local orders. The archimedean checks use numerical approximations.
- The field and height estimates, the full interpolation and the asymptotic claims are written proofs. Neither benchmark nor integer abc follows from these bounds.
