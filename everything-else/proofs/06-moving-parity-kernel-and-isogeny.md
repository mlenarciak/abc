# Sharp Moving Parity Kernel on r^4 + s^4 and Cyclic Four-Isogeny Denominators


---

## The sharp weight of a moving parity kernel

Put $H=r$ for primitive $r>s>0$ odd and prime to 3, and let $J=\operatorname{rad}(rs(r-s)(r+s))$. Choose any nonempty collection of the following homogeneous quartics, multiply its members to obtain $F$, and write $d=\deg F$:
$$
 r^4+s^4,\qquad 3r^4+2r^2s^2+3s^4,\qquad 3r^4-2r^2s^2+3s^4.
$$
Write $K=\operatorname{sf}(F(r,s))$, the product of primes with **odd** valuation. These three polynomials give $2F_1,4F_2,4F_3$ at deep-power exponent two. Multiplication by these fixed constants changes the parity kernel by at most a fixed factor. The polynomial $F$ is separable: each even quartic has distinct roots, the two nonmonic quartics differ by $4r^2s^2$, and their differences from three times the first are $\pm2r^2s^2$. No selected factor vanishes at $0,1,-1,\infty$.

**Sharp equivalence.** For every fixed $0\le\lambda\le1/2$, ordinary integer abc is equivalent to
$$
 \text{for every }\varepsilon>0,\qquad
 J K^\lambda\gg_{F,\lambda,\varepsilon}H^{2+\lambda d-\varepsilon}
 \quad\text{on all the indicated primitive pairs}.
$$
For each fixed $\lambda>1/2$, this assertion is unconditionally false.

Indeed, the binary-form consequence of abc applied at the union of the $d$ quartic marks and the four rational marks gives $J\operatorname{rad}(F(r,s))\gg H^{d+2-\varepsilon}$. At a prime of exponent $e\ge1$, $2\le e+(e\bmod 2)$, hence $\operatorname{rad}(F)^2\le |F|K\ll_F H^dK$. This gives the endpoint $\lambda=1/2$. For $\lambda=0$ use the four rational marks alone. Geometric interpolation gives every intermediate weight. In the converse direction $K\le |F|\ll_F H^d$, so the claimed inequality gives $J\gg H^{2-\varepsilon}$. To recover ordinary abc from these restricted parameters, start with a primitive addition $a+b=c$. If the two odd entries are prime to 3, take them in decreasing order as $r,s$. One of $r\pm s$ is the even entry; the other is $O(c)$. Otherwise take $r=D+E$ and $s=|D-E|$ with $D$ the odd multiple of 3 and $E$ the even entry. Now one of $r,s$ is the third entry and $r+s,r-s$ are $2D,2E$ in some order. Both charts have $H\asymp c$, primitive odd 3-unit parameters and $J\ll c\operatorname{rad}(abc)$. The one equal-odd-entry case is $1+1=2$. Thus $\operatorname{rad}(abc)\gg c^{1-\varepsilon}$ for every $\varepsilon>0$, equivalent to abc by changing the slack. Source charts · [Binary-form inequality, Proposition 6.1 (Granville)](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/heights-and-quantitative-arithmetic-on-stacky-curves/5A484D7A9F8321A733957DE259C112A8)

**Sharpness on each individual quartic.** Write $f(t)=a t^4+b t^2+c$, and take $N=f(5)$, respectively $626,1928,1828$. The smooth genus-one completion of $z^2=Nf(t)$ has the point $P=(5,N)$. It maps to the elliptic curve
$$y^2=x^3+Bx^2+Cx,\qquad B=Nb,\quad C=N^2ac,$$
by $(x,y)=(Nat^2,Na t z)$. The point at $t=5$ maps to a nontorsion point: on the integral short model $X=9x+3B,Y=27y$, the $X$-coordinate of its double is respectively $876096/25,8174064/25,7610664/25$. Nagell–Lutz excludes torsion in each case. The short equation is $Y^2=X^3+(81C-27B^2)X+54B^3-243BC$. Exact arithmetic check · Receipt

To guarantee infinitely many rational points on the **specific quartic twist**, take $P$ as origin and $P'=(5,-N)$. A nonconstant morphism of elliptic curves is a homomorphism after translation by the image of the origin. Its value at $P'$ after this translation is minus twice the displayed nontorsion point. Thus $P'$ has infinite order in this group law. In the compact group of local points at $\mathbb R,\mathbb Q_2,\mathbb Q_3$, there are infinitely many distinct multiples of $P'$ tending to the origin $P$ (take differences of a convergent subsequence). The corresponding rational slopes therefore have $t>1$ and are units at 2 and 3. After writing them in lowest terms, $r,s$ meet every stated normalization. Their heights are unbounded since the slope map has finite degree. On this sequence $\operatorname{sf}(s^4f(r/s))=\operatorname{sf}(N)$ is fixed. For any union containing this factor it follows that $K\ll_F H^{d-4}$, and $J\ll H^4$. For $\lambda>1/2$, choose $0<\varepsilon<4\lambda-2$: then $4+\lambda(d-4)<2+\lambda d-\varepsilon$, as required for the contradiction.

**The bare kernel and a pullback obstruction.** Applying the binary-form inequality to $F$ alone gives $K\gg_{F,\varepsilon}H^{d-4-\varepsilon}$ under abc. The sequences above disprove any stronger fixed exponent. At $d=4$ the displayed lower bound follows unconditionally from $K\ge1$. At $d=8,12$ we do not deduce a converse for this unweighted estimate. Its exponent agrees with the canonical-divisor exponent in Granville's treatment of quadratic twists. In contrast the endpoint of the equivalence above is precisely the strengthened inequality $K\gg H^{d-4-\varepsilon}(H^4/J)^2$. [Granville, *Rational and Integral Points on Quadratic Twists*](https://academic.oup.com/imrn/article-abstract/doi/10.1093/imrn/rnm027/670466)

Here is a limit of a common proof of the unweighted converse. Pull the $d$ geometric branch points back along any fixed degree-$D$ rational map on the projective line in characteristic zero. Let $b$ count pullback points of odd multiplicity. For each multiplicity $e$, $e-\mathbf1_{e\text{ odd}}\le2(e-1)$. Riemann–Hurwitz gives $b\ge dD-2(2D-2)=(d-4)D+4$. After removing a square, the pullback is represented up to a fixed scalar by a squarefree binary form of degree $b$ (the original degree is even). If the only arithmetic savings credited come from the three rational source marks $0,1,\infty$, bounding all remaining factors by their degrees leaves at least $b-3\ge(d-4)D+1$ degrees. Even if all three are present, this direct estimate is one full power above the exponent $(d-4)D$ supplied by the bare kernel test at the image. This is a limitation of that degree count; it does not exclude other arithmetic savings on the remaining factors.


---

## Integer abc as a uniform denominator estimate on a cyclic four-isogeny

For every coprime odd $r>s>0$ prime to 3, write $r^4+s^4=2dh^2$ with $d$ squarefree and $h>0$. Put $D=2d$, $H=r$, $T=rs(r^2-s^2)$ and $B=T/4$. The source curve $E_D:y^2=x^3+D^2x$ contains the two signed points above $x=D(r/s)^2$. Write $x''$ for their common image abscissa on the integral target model in the four-isogeny formulas.

**Criterion.** Ordinary integer abc is equivalent to the following single inequality on these marked points. For every $\epsilon>0$ there is $C_\epsilon$ independent of both $D$ and the point such that
$$
\underbrace{\frac{H^4}{B}}_{\text{real size loss}}\;
\underbrace{\frac{B}{\operatorname{rad}(B)}}_{\text{repeated-prime loss}}
\le C_\epsilon\sqrt{d}\,H^\epsilon,
\qquad B=\sqrt{\operatorname{den}(x'')}.
$$
The real factor is exactly $4H^3/[s(H-s)(H+s)]$. Each factor on the left can grow, so a uniform bound only on the second omits a loss at slopes approaching zero or one in the $s/r$ chart.

**Forward.** The R115 binary-form estimate for the single quartic at weight one half gives $\operatorname{rad}(T)\sqrt{2d}\gg_\epsilon H^{4-\epsilon}$. Exact cancellation leaves $8\mid T$, so removing 4 preserves its radical. Substitution gives the stated estimate. Binary-form theorem and its hypotheses

**Reverse with explicit height loss.** Since $d\le(r^4+s^4)/2\le H^4$, the criterion gives $H^{2-\epsilon}\le C_\epsilon\operatorname{rad}(T)$. For an ordinary positive primitive addition of height $c$, let $R=\operatorname{rad}(abc)$. In the direct chart the two odd terms are $r,s$; one of $r\pm s$ is the even term, and the unused factor is at most $2c$. Thus $c/2\le H\le c$ and $\operatorname{rad}(T)\le2cR$. In the alternative chart $r=D_0+E_0,s=|D_0-E_0|$ with $D_0$ the odd multiple of 3 and $E_0$ the even entry. One of $r,s$ is the third entry, and the other is at most $2c$. The two remaining marks are $2D_0,2E_0$, and $2\mid R$. Hence again $\operatorname{rad}(T)\le2cR$, with $c\le H\le2c$. Both charts meet the oddness and 3-unit conditions. It follows for $0<\epsilon<1$ that $c^{1-\epsilon}\le 2^{3-\epsilon} C_\epsilon R$. Taking $\epsilon=\delta/(1+\delta)$ proves the usual abc exponent $1+\delta$. The sole equal-odd-entry case $1+1=2$ is absorbed in the constant. Source charts

**Kernel-checked scope.** The Lean module proves the integer gcd is exactly 4, the actual rational denominator of the squared fraction is $(T/4)^2$, and the Mathlib radical of that denominator equals $\operatorname{rad}(T)$. It proves the rational identity substituting the recentered abscissa into the second isogeny, and the identity multiplying the two losses. The arithmetic declarations require neither squarefreeness of $d$ nor the exclusions at 3. The global iff above uses the cited binary-form theorem and the written chart estimates.

Run `python3 replay.py` to compile with warnings as errors, replay both modules with leanchecker, and check the receipt byte for byte. Outside the project set MATHLIB_DIR to the pinned built checkout and supply Lean 4.32.0 on PATH.
