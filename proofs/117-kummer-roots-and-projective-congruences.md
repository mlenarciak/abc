# Kummer roots and projective congruences for squarefree parts

The [seven-page paper](../papers/kummer-roots-and-projective-congruences.pdf) and [TeX source](../papers/kummer-roots-and-projective-congruences.tex) use the growing-degree discriminant estimate of [Note 116, Proposition 4](116-squarefree-parts-with-a-growing-exponent.md). These are written arguments for independent review. Write $\operatorname{sf}(M)$ for the positive squarefree integer $D$ with $M=D Y^2$, and $\log_i$ for the iterated natural logarithm.

## 1. The two applications have different rates

For $1+169\cdot29^{2n}=D_nY_n^2$, $D_n$ squarefree, and any fixed $\gamma<2\log2$, for all sufficiently large $n$,
$$
 \log D_n\ \ge\ (\log n)
       \exp\left(\gamma\,\frac{\log_3 n}{\log_4 n}\right).
$$
This doubles the upper limit for $\gamma$ from Note 116. Its conclusion on the product of large primes in the cofactor continues to hold over this wider range. The lower bound on $\log D_n$ is still $n^{o(1)}$. To exclude a benchmark exception by size alone one needs to exceed $(n/2)\log29+\log170$.

For every fixed integer $a>1$, either sign, and $\gamma<0.6736\log2$, the rank-one result has **one more exponential**. For all sufficiently large $n$,
$$
 \log\operatorname{sf}(a^n\pm1)\ \ge\ (\log n)
       \exp\left(\exp\left(\gamma\,\frac{\log_3 n}{\log_4 n}\right)\right).
$$
The case $a=2$ is relevant to [Siksek’s questions about Mersenne numbers](https://mathoverflow.net/questions/149511/squarefree-parts-of-mersenne-numbers). For the auxiliary primes we use the scale-dependent bound in [Fan and Pollack, page 8, just after (3.15)](https://arxiv.org/pdf/2510.14167v1#page=8). Their proof gives the lower bound with $Y$ on the right before passing to the infinitely many integers in their final statement. This distinction matters for a conclusion at every sufficiently large index.

More generally, for coprime $u,v>0$ with $u/v$ in a fixed rank-$s$ multiplicative subgroup of the positive rationals, use $H=\log(2\max(u,v))$ in place of $n$ and $\operatorname{sf}(|u\pm v|)$ for the squarefree part, omitting a zero argument. For $s\ge2$ the first formula holds with $\gamma<(s/(s-1))\log 2$. For $s=1$ the second formula applies. Corollary 2 also treats varying generators.

## 2. Selecting primes and controlling the ramification

**Lemma 3 is a separate result on projective congruences.** Given prescribed lines through zero in $\mathbf F_\ell^s$ at sufficiently many primes $\ell$ in a dyadic interval of scale $L$, one can find a single nonzero integer vector of maximum norm below $\exp L$ lying on the prescribed lines with **nonzero** reduction at
$$
 R=\left\lfloor \frac{s}{s-1}(1-\eta)\frac{L}{\log L}\right\rfloor
$$
of the primes. Here $s\ge2$, $0<\eta<1/(2s)$, and a pool of $(s+1)R$ primes suffices. The choice of the subset is part of the conclusion. Minimizing the area under a piecewise linear function of subspace covolumes permits a descent when the congruence lattice is highly skewed.

In the application the lines come from the exponent vector $n$ of $u/v$. Let $J$ be the product of the selected primes, $g=\gcd(J,n_1,\ldots,n_s)$, $j=J/g$. A change in the degree of an auxiliary root now gives
$$
 f(T)=T^c-\theta^j T^b+\frac{e}{cx_0},\quad
       e=c-b,\quad J\mid e,\quad \gcd(b,c)=1,
$$
$$
 Z_*=(b/c)^b\,\theta^{jc}x_0^e,\qquad
    Z_*^{mg}=\epsilon u/v,\qquad \mathbf Q(\theta)=\mathbf Q(Z_*).
$$
The discriminant of $f$ contains the factor $1-Z_*$ exactly once. At any good prime only one place of the auxiliary field can have $Z_*\equiv1$, and that place has degree one. There is only one possible double root in the reduction there. The squarefree part therefore pays for the ramification without a factor from the auxiliary degree.

Each divisor of $g$ supplies a branch with a disjoint set of possible moving ramified primes. At a root $z$ of $f$, put $y=\theta z^{-e/j}$. The $\tau(j)$ cyclotomic factors of $1-y^j$, with signs chosen to have constant term one, give the units for the discriminant estimate. Summing over the branches yields a factor $\tau(g)\tau(j)=2^R$.

## 3. Checks and limits

- [ProjectiveSelection.lean](../lean/ProjectiveSelection.lean) checks nesting of maximizing subspaces and stability under one exchange given the rank and volume inequalities.
- [TrinomialKummerParameters.lean](../lean/TrinomialKummerParameters.lean) covers the simultaneous congruences and exponent choices, power identities, signs and equality of the auxiliary fields.
- [TrinomialKummerDiscriminant.lean](../lean/TrinomialKummerDiscriminant.lean) proves the coprime binomial resultant and the trinomial discriminant. [TrinomialKummerRamification.lean](../lean/TrinomialKummerRamification.lean) checks the contact and critical-root calculations in the good characteristics.
- [Exact integer tests](../scripts/projective_kummer.py) check 3,120 samples in rank two, 23 signed exponent examples including the benchmark indices 483 and 739, and the margin in the Fan–Pollack constant using rational bounds for logarithms. [PARI/GP](../scripts/trinomial_kummer.gp) tests 30 covers, 48 branches and 30 fields, including repeated prime powers and cases where $g,m$ share a prime.

The full geometric selection, prime distribution, local ramification and height arguments remain written proofs. [Note 00](00-effective-abc.md) gives the later result for integer abc and the benchmark.
