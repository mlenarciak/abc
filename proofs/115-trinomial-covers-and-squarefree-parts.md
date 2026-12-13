# Squarefree parts of sums and differences of supported integers

The [eight-page paper](../papers/trinomial-covers-and-squarefree-parts.pdf) and [TeX source](../papers/trinomial-covers-and-squarefree-parts.tex) give a written proof for independent review. Write $\operatorname{sf}(N)$ for the positive squarefree integer $D$ with $N=DY^2$. Only the primes of odd valuation occur in $D$.

## 1. More than any fixed power of the logarithm

Fix a finite set $S$ of primes. For coprime positive integers $u,v$ supported on $S$, either sign with $u\pm v\ne0$, and every fixed $M>0$, Theorem 1 gives
$$
  \operatorname{sf}(|u\pm v|)\gg_{S,M}
                             \big(\log(2\max(u,v))\big)^M.
$$
Theorem 2 allows one side to have an additional factor with unrestricted prime divisors. For each $S,M$ there is a fixed $m\ge1$ such that, for every positive integer $t$ with $\gcd(ut,v)=1$ and $ut^m\pm v\ne0$,
$$
  \operatorname{sf}(|ut^m\pm v|)\gg_{S,M}
                             \big(\log(2\max(ut^m,v))\big)^M .
$$
The order of the quantifiers matters. The exponent $m$ and the constants may grow very rapidly with $M$.

For Mersenne numbers this gives $\operatorname{sf}(2^n-1)\gg_M n^M$ and at most $O_\epsilon(X^\epsilon)$ distinct such squarefree parts through $X$. Compare [Siksek’s two questions](https://mathoverflow.net/questions/149511/squarefree-parts-of-mersenne-numbers) and the [odd-valuation primitive divisor theorem of Granville](https://arxiv.org/pdf/1212.6306#page=2).

## 2. Benchmark consequence

Write $F_b=1+169\cdot29^{2b}=D_bY_b^2$ with $D_b$ squarefree. For **every** fixed $M>0$,
$$
       D_b\gg_M b^M,\qquad
       g^2\mid F_b,\ g>0\quad\Longrightarrow\quad
                    g\ll_M 29^b/b^M.
$$
For the square divisor use exponent $2M$ in the first estimate. This improves the [fourth-power estimate](113-squarefree-parts-of-two-squares.md) while allowing all prime factors to vary.

Combine the result with the [uniform sieve in Note 48](48-primes-in-a-single-cofactor.md). For any fixed $C>0$ put $y=C\log b\,\log\log\log b$. Then
$$
      \log\prod_{\ell\mid D_b,\ \ell\le y}\ell
                       \ll y/\log\log y=O_C(\log b).
$$
Choose the power in the theorem larger than $M$ plus the implied constant. This gives
$$
    \prod_{\ell\mid D_b,\ \ell>y}\ell\gg_{C,M} b^M,\qquad
    \frac{P^+(D_b)}{\log b\,\log\log\log b}\longrightarrow\infty .
$$
Here $P^+$ is the largest prime divisor. Every prime of this product occurs to odd valuation in the cofactor $F_b/p^2$ when $p^2\mid F_b$.

A benchmark exception would satisfy $p^4\ge29^{3b}$, leaving a cofactor at most $170\cdot29^{b/2}$, smaller than $p$ for large $b$. The lower bound above can still fit under that exponential ceiling. [Note 00](00-effective-abc.md) gives the later result for integer abc and the benchmark.

## 3. Why the degree can buy more independent functions

Set $X=\pm u/v$, with the sign giving the desired absolute value in $v(1+X)$. Choose a product $h$ of distinct odd primes outside $S$ in a single dyadic interval. The power map of exponent $h$ permutes the units modulo $h$. Reducing the exponents of $X$ first modulo $h$ and then modulo a carefully selected degree $d$ yields
$$
    X=A x^d,\qquad h\mid d,\qquad (d-1)/A=B^h
$$
with only finitely many triples $(A,B,d)$ for fixed $S,h$.

Take a root of
$$
               Ax Z^d+dZ-(d-1)x=0 .
$$
After making the polynomial monic its discriminant is a fixed factor times $(1+X)/(Ax)^d$. At every good prime dividing $1+X$ only one double root is possible. Its local quadratic factor ramifies precisely for odd valuation. Thus the absolute discriminant of **any root field** is $\ll_{S,h}\operatorname{sf}(|u\pm v|)$, without an irreducibility hypothesis.

Choose the root $z$ large where $x$ is small. For $w=B z^{-d/h}$, both $w$ and $1-w^h=-d/(Axz^{d-1})$ are units outside a fixed set. The factors $1-w$ and $\Phi_j(w)$ for $j\mid h,\ j>1$ approach one at a common place. Each fixed nontrivial multiplicative relation eventually fails because the factors have disjoint zero sets. Proposition 3 uses Minkowski’s theorem, a binary expansion in the interpolation grid and a determinant to force a discriminant exponent at least $2\tau(h)$ in logarithmic height. The number $\tau(h)$ of divisors is arbitrarily large.

For the unrestricted factor, choose $m$ divisible by $d(d-1)$ for every degree in the finite list. At a new prime a local rescaling gives separable reduction. One now takes $w$ near one and uses ratios of cyclotomic polynomials, with degrees balanced so valuations over all new primes cancel. Section 4 includes an application to the irreducible polynomials $1+(d-1)t^{d(d-1)}$ for $d\equiv3\bmod4$.

## 4. Verification

- [TrinomialDiscriminant.lean](../lean/TrinomialDiscriminant.lean) proves the resultant and discriminant formula in arbitrary degree and the repeated-root criterion over fields.
- [TrinomialParameters.lean](../lean/TrinomialParameters.lean) proves the coprimality for the auxiliary primes, the modular power choice, the signed exponent identities, the normalized product and the finite exceptional set for each fixed relation.
- [TrinomialMoving.lean](../lean/TrinomialMoving.lean) checks the change of scale, separable reduction, valuation cancellation and exceptional set for the ratios.
- [PARI/GP](../scripts/trinomial_cover.gp) tests 100 covers, including reducible cases, 101 fields and the polynomial of degree 170 for $b=85$. The [second script](../scripts/trinomial_moving.gp) tests 25 covers with an unrestricted factor and 32 local rescalings.
- The [integer checks](../scripts/trinomial_parameters.py) test 159 signed parameter sets and four binary grids using the [shared rank calculation](../scripts/benchmark_log_lattice.py).

The passage to the field discriminant, the matching of ideals, the general interpolation argument and the asymptotic conclusions are written proofs.
