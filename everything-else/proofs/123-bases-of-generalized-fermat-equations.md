# A lower bound for the bases in the generalized Fermat equation

Let $x^A+y^B=z^C$ in positive integers, with $\gcd(x,y)=1$. Set $H=\log(z^C)$ and $T=\log H$.

**The pure-power bound follows more strongly from existing results.** Write $M_v=\max(1,\log v)$. The real estimate in [Pasten, Theorem 2.1(i)](https://arxiv.org/pdf/2312.03566#page=3) gives $H-\log(x^A)\ll M_yM_z\log H$ after ordering $x^A\le y^B$. If $w^e$ is the unique even term, the 2-adic estimate in part (ii) applied to a signed ratio of the two odd terms based on $u,v$ gives $e\ll M_uM_v\log H$. Since $\log(x^A)\le e\log w$, this gives
$$
   H\ll M_x M_y M_z\log H,\qquad
   \max(\log x,\log y,\log z)\gg(H/\log H)^{1/3}.
$$

## The determinant as a worked example

The [paper](../papers/bases-of-generalized-fermat-equations.pdf) and [TeX source](../papers/bases-of-generalized-fermat-equations.tex) give the following **written result for independent review**. For all sufficiently large $H$,
$$
  \max(\log x,\log y,\log z)> H^{1/100},\qquad \min(A,B,C)<H^{99/100}.
$$
There is no hypothesis on the radical. The estimate is compatible with three exponents greater than two. The application here is independent of the later [integer abc proof](00-effective-abc.md).

## Why two estimates suffice

Assume all three base logarithms are at most $H^{1/100}$. Order the summands so that $x^A\le y^B$. Applying [Bugeaud, Mignotte and Siksek, Theorem 9.4](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=21) to $1-y^Bz^{-C}$ gives $\log(x^A)=H-o(H)$. Thus $A,B,C\gg H^{99/100}$.

Proposition 2 of the paper bounds both $\operatorname{lcm}(A,B)$ and $\operatorname{lcm}(A,C)$ by $2000H/T$. The identity relating a gcd and an lcm then gives
$$
  \gcd(A,B,C)\ge \frac{ABC}{\operatorname{lcm}(A,B)\operatorname{lcm}(A,C)}
       \gg T^2 H^{97/100}.
$$
Eventually the three exponents have a common divisor greater than two, contradicting [Wiles, Theorem 0.5](https://wstein.org/edu/Spring2003/21n/papers/Wiles,Modular_Elliptic_Curves_and_Fermats_Last_Theorem.pdf#page=6).

## Two points to check in the proposition

1. **Adjustment before interpolation.** For two terms $u^a,v^b$ a large lcm makes the group $H(\mathbf Z/a+\mathbf Z/b)$ fine enough to realize the shift in (1). This replaces a simultaneous approximation of the individual prime exponents in [Note 122](122-simultaneous-relations.md). A common small residue still leaves at least $H^{0.10-o(1)}$ usable indices. The exceptional set in (4) is small enough to apply [Guth and Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=2).
2. **Counting the cost of elimination.** At a scale $P$ of order $H^{1/100}T$, the logarithmic cost per degree is comparable to the desired saving. In (8) the increase of a row of horizontal index $\nu$ is bounded using only $K-|\nu|$ available increments on a chain of binomial coefficients. The weighted count in (9)–(10) leaves the strict comparison $0.00814653\ldots>0.00790009\ldots$. A solution would force the larger constant to be at most the smaller one up to $o(1)$.

## What was checked

* [FermatBaseBound.lean](../lean/FermatBaseBound.lean) checks the gcd deduction, the exact mean degree of a simplex and the strict rational margins. [TwoSideMinor.lean](../lean/TwoSideMinor.lean) and [SteppedInterpolation.lean](../lean/SteppedInterpolation.lean) cover ingredients of elimination and interpolation.
* [The verification script](../scripts/fermat_base_bound.py) tests 85,184 triples of exponents, 83 signed adjustments, six finite triangular blocks, 7,743 inverse entries and the weighted counts on four grids, up to $D=3{,}400{,}102{,}000$. It uses exact integers and fractions for the inequalities.

The determinant proof and the external number theory inputs remain outside the formalization.
