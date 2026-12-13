# Interpolation and the mean exponents of large primes in abc triples

The [eight-page paper](../papers/interpolation-and-mean-exponents.pdf) and [TeX source](../papers/interpolation-and-mean-exponents.tex) refine [Note 114](114-small-radicals-large-exponents.md). They study the conditions for a sequence to approach the constant in an upper bound. [Note 119](119-two-interpolation-scales.md) later excludes the limiting constant.

## 1. A continuous family of prime bounds

Let $a+b=c\to\infty$ be a sequence of primitive positive triples. Put $H=\log c$, $T=\log H$, $U=\log\operatorname{rad}(abc)$ and suppose $T\log T/U\to\alpha>0$. Write $e_p=v_p(abc)$, $s_p=Ue_p/H$ and $t_p=(\log p)/U$. If $s_p\to s>0$ and $t_p\to t$ along a choice of primes, then $t>0$ and
$$
 \alpha\le\inf_{\xi\ge0}\left(t\xi+\frac1s\frac{\xi}{e^\xi-1}\right).
$$
Use the continuous value at zero. In particular for $0<\delta\le\alpha/2$,
$$
 \limsup\sum_{\substack{p\mid abc\\ \log p\le\delta U}}
             \frac{e_p\log p}{H}
   \le \frac{\alpha}{\delta^2}\exp(1-\alpha/\delta).
$$
The second bound follows by substituting $\xi=\alpha/t-1$, bounding the largest $s_p$ in the range by passage to a subsequence and using $\sum t_p=1$.

## 2. Conditions at the limiting constant

Suppose $\alpha=1/3$. For $Z=a,b,c$ let $S_Z$ consist of the primes dividing $Z$ with $\log p\ge U/8$ and let $d_Z$ be its size. Eventually $d_Z$ is one or two. The primes in $S_Z$ have $\log p\sim U/(3d_Z)$ and $e_p\sim 3H/U$. The remaining primes have total log radical $o(U)$ and total weighted contribution $o(H)$ on each side.

**Equality of means is exact.** For all sufficiently late triples
$$
 \frac1{d_a}\sum_{p\in S_a}v_p(a)
 =\frac1{d_b}\sum_{p\in S_b}v_p(b)
 =\frac1{d_c}\sum_{p\in S_c}v_p(c).
$$
For instance, when there is one large prime each on $a,b$ and two on $c$, the two individual exponents on $a,b$ would have to be equal, and the sum of those on $c$ would have to be twice this common integer.

## 3. What enters the proof

The first estimate varies the sizes of successive steps in the interpolation lemma of [Pasten, Lemma 2.1](https://arxiv.org/pdf/2612.02284v1#page=2). Each step can use a fraction of the preceding label. The resulting geometric progression produces the quotient $\xi/(e^\xi-1)$. The limiting prime sizes follow from its derivative at zero together with the tail estimate and the exponent cap in [Paper 18, Corollary 5](../papers/small-radicals-large-exponents.pdf).

For unequal means a single rational parameter separates the two groups of exponents modulo one. A triangular interpolation region bounds the cost of the denominator primes after taking differences in the vertical coordinate. The contradiction is the explicit false inequality $1/4\le 1/100+24/999$.

- [FractionalInterpolation.lean](../lean/FractionalInterpolation.lean) and [TriangularInterpolation.lean](../lean/TriangularInterpolation.lean) prove vanishing of the integer tables in the respective weighted polynomial classes by differences, reduction and divisibility. See `integer_grid_vanishing` and `integer_triangle_vanishing`.
- [ExponentPhases.lean](../lean/ExponentPhases.lean) proves the simultaneous approximation with a lower bound for a prescribed nonzero integer linear form, used in (8).
- The [fractional](../scripts/fractional_interpolation_check.py) and [triangular](../scripts/triangular_interpolation_check.py) tests check 370 quotient blocks over finite fields and 12 integer grids. The second includes both families of determinant rows and the vertical differences. A [separate test](../scripts/exponent_phases.py) checks 863 unequal pairs of means with exact arithmetic, including both signs of their difference.

The height estimates, determinant applications and limiting arguments are written proofs for review. These necessary conditions do not establish integer abc.
