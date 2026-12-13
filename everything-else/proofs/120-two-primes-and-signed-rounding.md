# Two interpolation primes and signed rounding in the abc problem

Let $a+b=c\to\infty$ run over primitive positive triples. Put $H=\log c$, $T=\log H$, $\tau=\log T$, $\Lambda=T\tau$ and $U=\log\operatorname{rad}(abc)$. Write $\log_i$ for the $i$-fold iterated natural logarithm.

The [paper](../papers/two-primes-and-signed-rounding.pdf) and [TeX source](../papers/two-primes-and-signed-rounding.tex) give the following **written result for independent review**.
$$
 U\ge(2-o(1))T\log T\,\log_3 T,
 \qquad
 \log\log c\le\left(\frac12+o(1)\right)
                   \frac{U}{(\log U)\log_3 U}.
$$

Relative to the scale of [Pasten, Theorem 1.1](https://arxiv.org/pdf/2612.02284v1#page=2) and the constant improvement of [Note 119](119-two-interpolation-scales.md), the extra divisor $\log_3 U$ tends to infinity. In terms of the radical $R=\operatorname{rad}(abc)$ this is $\log_4 R$. The bound remains far from the abc estimate $H\le(1+o(1))U$.

## 1. The source of the extra iterated logarithm

It suffices to consider triples with $U/\Lambda\le3\log\log\tau$. Fix a small $\epsilon>0$. At each scale
$$
      (\log\tau)^2\le\nu\le\sqrt\tau
$$
count primes $p\mid abc$ at which $u_p=\Lambda v_p(abc)/H\ge e^{-(1+\epsilon)\nu}$. Let $m(\nu)$ be their number. The two estimates in (3) of the paper are

- Every counted prime has $\log p\ge(1-2\epsilon)\Lambda/\nu$.
- There are at least $(2-4\epsilon)\nu/\log\nu$ counted primes.

A prime contributes at most $(\log p)/((1-2\epsilon)\Lambda)$ to the integral of $m(\nu)$ against $d\nu/\nu^2$. The lower bound on the same integral is
$$
 (2-4\epsilon)\int_{(\log\tau)^2}^{\sqrt\tau}\frac{d\nu}{\nu\log\nu}
   =(2-4\epsilon)\big(\log\log\tau-\log(4\log\log\tau)\big).
$$
This gives the result as $\epsilon$ tends to zero. The first estimate uses [Note 118](118-interpolation-and-mean-exponents.md) with varying parameters and [Paper 18, Proposition 4](../papers/small-radicals-large-exponents.pdf) to control the archimedean error and the smallest possible prime.

## 2. Why the number of primes is constrained

If the second estimate fails, simultaneous rounding with two integer parameters $j,k$ approximates $(j+k)u_p$, $ju_p$, $ku_p$ on three sides $X,B,C$. Coarse records control individual errors. Three finer records control the signed sum on each side, and a fourth fixes the error at one prime on $C$. If subtracting two records gives zero difference in $j+k$, the proof exchanges $X$ and $B$ and changes signs. The distinguished prime stays on $C$.

The signed errors enter the local estimates of an auxiliary determinant. At primes of $X$ we remove more terms in the Taylor expansion with high degree in one variable. The number of additional polynomial rows is exponentially small relative to the original polynomial rank. Proving independence of every extra row is unnecessary.

To compare ranks we use two distinct primes in one short interval and choose labels simultaneously by Fourier orthogonality. This lets two interpolation problems use independent lists of labels on the same columns. The width of the second grid can then cancel the exponential factor in the ratio of row counts. The block divisibility theorem from [Paper 23, Section 7](../papers/two-interpolation-scales.pdf) controls the remaining rank loss.

## 3. Verification and dependencies

- [TwoParameterRounding.lean](../lean/TwoParameterRounding.lean) proves simultaneous matching with the three signed sums and one finer coordinate, handles the change of side, and checks the signed allowance formulas.
- [AdaptiveRounding.lean](../lean/AdaptiveRounding.lean) covers signed Taylor terms, the weighted record identity and the finite mesh version of the count. [EnlargedShell.lean](../lean/EnlargedShell.lean) proves the gain from the second cutoff.
- [Exact rounding tests](../scripts/two_parameter_rounding.py) check 2,250 matches, including 168 exchanges, 334 pairs of opposite signs and 1,028 examples with a negative allowance. They also check 139,230 signed bounds for vertical differences and 256 reciprocal intervals.
- [Interpolation tests](../scripts/enlarged_shell_check.py) verify visits for both primes, 637,916 local Taylor terms and the extra row count formula.

The external inputs include [Pasten’s product bound, Theorem 1.10](https://arxiv.org/pdf/1705.09251#page=8) and the prime estimate of [Dusart, Theorem 6.9](https://arxiv.org/pdf/1002.0442#page=9). The article builds on the interpolation and rank lemmas of Papers 22 and 23. The parameter choices, Fourier argument, determinant estimates and limiting argument remain written mathematics. No full proof of abc is claimed.
