# Simultaneous relations among the exponents of an abc triple

Write $a+b=c$ with $a,b$ coprime and positive. Put $H=\log c$, $T=\log H$, $U=\log\operatorname{rad}(abc)$. For $p\mid abc$ put $e_p=v_p(abc)$.

The [paper](../papers/simultaneous-relations.pdf) and [TeX source](../papers/simultaneous-relations.tex) give the following **written result for independent review**. There are absolute $c_0,\delta>0$ such that, if $T$ is sufficiently large and $U\le c_0T^2/\log T$, the following holds for any ordering $X,B,C$ of the three sides. There are signed integers $h_p$ with
$$
  \max_p |h_p|\le 3\cdot10^5 U/T,\qquad
  S_Z=\sum_{p\mid Z}h_p e_p,\qquad
  S_X>H/T,\quad S_B=S_C,\quad |S_X-S_C|\le H^{1-\delta}.
$$

The chosen pair has **exactly equal sums**. The remaining side is close to this value. The coefficient vector can depend on the pair. Theorem 2 permits different bounds on different coefficients and imposes a condition on the fractional part of $2G S_X/H$ for any prescribed $T/16\le G\le T/8$.

## A consequence for perfect powers

Suppose $a=x^{A_1}, b=y^{A_2}, c=z^{A_3}$. Under the same small-radical hypothesis, the positive common sum for a pair of sides is divisible by the least common multiple of their exponents. The paper obtains
$$
  \operatorname{lcm}(A_i,A_j)\ll HU/T^2,\qquad
  A_1A_2A_3\ll H^2(U/T^2)^2.
$$
The product bound uses [Wiles, Theorem 0.5](https://wstein.org/edu/Spring2003/21n/papers/Wiles,Modular_Elliptic_Curves_and_Fermats_Last_Theorem.pdf#page=6) to bound the triple gcd by two. In particular any family with $A_1 A_2 A_3\gg H^2$ must satisfy $T\ll\sqrt{U\log U}$.

## Why one pair agrees exactly

The determinant in Section 2 excludes a shifted simultaneous approximation of the three exponent lists. It uses six consecutive labels on a triangular grid. The two scale parameters in (10) differ by a small relative amount that produces a net gain of order $T$. The elimination of a unit minor, also used in [Note 121](121-prime-powers-on-two-sides.md), is important because there can be far more polynomial rows than exponential rows.

The shift on two sides is free to vary over an entire period. Averaging a trigonometric polynomial over that period keeps precisely the frequencies with equal sums on the two sides. There can be many primes with small exponents. The product integral $W$ in Section 4 bounds the entire surviving mass from above and occurs as a factor in the lower bound (17). Its size cancels in the comparison. A second average then selects a surviving frequency close to equality on the third side.

## Verification

* [SteppedInterpolation.lean](../lean/SteppedInterpolation.lean) checks the finite interpolation argument with consecutive labels. [TwoSideMinor.lean](../lean/TwoSideMinor.lean) covers the unit minor.
* [ResonanceMinorant.lean](../lean/ResonanceMinorant.lean) checks the Fourier coefficient bounds and distance inequalities with coordinate-dependent widths. [ResonanceTransfer.lean](../lean/ResonanceTransfer.lean) and [ProjectedResonance.lean](../lean/ProjectedResonance.lean) verify finite averaging, projection and selection lemmas.
* [ResonancePowers.lean](../lean/ResonancePowers.lean) proves the divisibility and product comparison given two positive common sums and the triple gcd bound.
* [Grid tests](../scripts/stepped_grid_test.py) check 2,220 independent rows and 216 inverse coefficients. [Fourier tests](../scripts/resonance_transfer_check.py) and [minorant tests](../scripts/resonance_minorant_check.py) include 47 product kernels, 282 cyclic expansions, 1,092 projected masses and 97,968 distance tests.

External inputs include [Pasten, Theorem 1.10](https://arxiv.org/pdf/1705.09251#page=8) and [Guth and Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=2). The assembly of the determinant, Fourier application and limiting arguments remain written mathematics. These conditions do not exclude every triple with a small radical.
