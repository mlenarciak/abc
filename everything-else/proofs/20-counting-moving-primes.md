# Counting exceptional pairs with unrestricted prime factors

Take coprime odd integers $0<s<r$ with $3\nmid rs$. Put $A=rs(r-s)(r+s)$, $J=\operatorname{rad}A$, $F=r^4+s^4=Dh^2$ with $D$ squarefree, and $W=J\sqrt D$. Write $N_\varepsilon(H)$ for the number of these pairs with $r\le H$ and $W<r^{4-\varepsilon}$. Signed integer abc is equivalent to boundedness of $N_\varepsilon(H)$ as $H\to\infty$ for every $\varepsilon>0$. [Equivalence and quantifiers](15-integer-abc-and-finite-exceptions.md)

**Theorem.** For $0<\varepsilon<4$, any $\eta>0$ and $H\ge2$,

$$
N_\varepsilon(H)\ll_{\varepsilon,\eta}
 H^{\max\{8/7,\,(4-2\varepsilon)/3\}+\eta}.
$$

Every prime in $A$ and $F$ can vary with the pair. For example, $\varepsilon=1/16$ gives exponent $31/24+\eta$ in a set of order $H^2$. The pair $(32195,18349)$ satisfies this strict exceptional inequality, and $r^4+s^4=1149506\cdot1016489^2$ with $1016489$ prime. Lean verifies the example and the optimization of the two written counting estimates below. [Lean certificates](../lean/MovingPrimeBounds.lean) · [Reproducible arithmetic](../scripts/moving_primes.gp)

## Counting small radicals in four linear factors

Work in $H/2<r\le H$. Set $n=(r,s,(r-s)/2,(r+s)/2)$. These four positive integers are pairwise coprime. The last two have opposite parity, so $J=\prod_i\operatorname{rad}(n_i)$. For each $n_i$ let $e_i$ be the product of its exact prime powers of exponent at least two, and $v_i=\operatorname{rad}(e_i)$. Empty products are one. Write $V=\prod_i v_i$, $E=\prod_i e_i$, $A_0=\prod_i n_i$. Then

$$
 JE=A_0 V,\qquad E\ge V^2,\qquad JV\le A_0.
$$

For any $Z\ge1$ we claim the shell count with $J\le Z$ is

$$
\ll_\eta H^\eta\bigl(Z/H^2+H^{8/7}\bigr). \tag{1}
$$

Fix dyadic ranges for the $n_i,e_i,v_i$ and for $m=\min(s,r-s)\asymp S$. Specify which of $s,r-s$ realizes the minimum. The number of choices of the four $v_i$ is $O(V)$ in these ranges. For each fixed $v_i$ there are $O_\delta(H^\delta)$ possibilities for $e_i$ for every $\delta>0$. Indeed, for $t>0$ the number of supported positive integers up to $H$ is bounded by $H^t\prod_{p\mid v_i}(1-p^{-t})^{-1}$. For all sufficiently large $p$ its Euler factor is at most $p^t$, giving $O_t(H^{2t})$ in total. The finitely many dyadic parameters cost a power of $\log(2H)$, absorbed by choosing $\delta$ smaller than $\eta$.

For a fixed tuple of $e_i$, the determinant of two distinct pairs in one orientation is a nonzero multiple of $E$. Each primitive linear congruence yields divisibility by its own $e_i$, and these are pairwise coprime. For the half-marks use $2e_i\mid r\mp s$. The reduced slopes $m/r$ lie in an interval of length $O(S/H)$ and have spacing at least $E/H^2$. Since $A_0\asymp H^3 S$, the count in this range is bounded by

$$
\ll_\delta H^\delta V(1+HS/E)\ll_\delta H^\delta(V+Z/H^2).
$$

For the complementary estimate select the three $n_i$ with smallest radicals. Their radical product is at most $J^{3/4}$. According to the omitted mark, the three give one of the primitive additions

$$
n_3+n_4=r,\quad n_3+s=n_4,\quad s+2n_3=r,\quad r+s=2n_4 .
$$

In the last two additions $r,s$ are odd. Thus each triple has pairwise coprime terms, radical product $R\le 2J^{3/4}$, and largest term $\asymp H$. The ordered triple and the choice of omitted mark recover the pair.

The number of primitive additions of these sizes with $R\le R_0$ is $O_\delta(H^\delta(H+R_0/H))$. Here is the dyadic version of Kane's argument. For the three terms let $v$ be the product of their three powerful-part radicals, and $K$ the product of the square roots of their largest square divisors. When $v\le H$, the lattice estimate in the proof of Proposition 7 gives $O_\delta(H^\delta(v+R_0/H))$. When $v>H$, one has $K\ge v$ and the product $Q$ of the three squarefree kernels is $O(H^3/K^2)$. Proposition 10 bounds the count by $O_\delta(H^\delta(Q+\sqrt{KQ}))$, which is $O_\delta(H^{1+\delta})$. Its conics have pairwise coprime squarefree coefficients, as required in Corollary 9. [D. M. Kane, Propositions 6, 7 and 10 and Corollary 9, pp. 7–10](https://arxiv.org/pdf/1104.2635#page=8)

If $V\le H^{8/7}$, use the four-factor lattice estimate. Otherwise $J\le A_0/V\ll H^{20/7}$, so $R/H\ll H^{8/7}$. Summing the dyadic ranges gives (1).

## Counting each squarefree kernel

For each fixed squarefree $D\le2H^4$, the number of pairs of height at most $H$ is $O_\eta(H^\eta)$, with the implied constant independent of $D$. Write $u=r/s$, $v=h/s^2$. The pair gives $(Du^2,D^2uv)$ on $E_D:y^2=x^3+D^2x$. The positive primitive slope is recovered from the point. After untwisting to the single curve $y^2=x^3+x$, the abscissa is $u^2$. Comparison of canonical height with half of logarithmic abscissa height gives $\widehat h\le\log H+O(1)$.

For any nontorsion rational point of $E_D$, write its untwisted abscissa as $a/b$ in lowest terms. Then $D\mid ab(a^2+b^2)$ and $D\le 2\max(|a|,b)^4$. The same height comparison gives $\widehat h\ge(\log D)/8-O(1)$. Finitely many small $D$ can be absorbed using the positive minimum nontorsion height on each Mordell–Weil lattice. Thus the squared minimum length is $\gg\log(2D)$. Torsion is uniformly bounded, and the rank is $O(1+\omega(D))$ by quadratic-twist descent. [Height calculation on this curve](08-round135-improvements-and-qcurve.md) · [García-Fritz–Pasten, Lemma 7.1](https://www.mat.uc.cl/~hector.pasten/preprints/RksAP.pdf#page=21)

Disjoint balls of radius half the minimum distance bound the count by

$$
 O(1)\left(1+C\sqrt{\frac{\log(2H)}{\log(2D)}}\right)^{O(1+\omega(D))}.
$$

Write $L=\log(2H)$, $d=\log(2D)$. For $d\le\sqrt L$ its logarithm is $O(\sqrt L\log(2L))$. For $d>\sqrt L$ use $1+\omega(D)\ll d/\log(2L)$ and $\log(1+C\sqrt{L/d})\ll L/d$, since $d\le5L$. This proves the claimed uniformity.

In a shell $h\asymp B$, the exception condition gives $J\ll_\varepsilon H^{2-\varepsilon}B$. Independently, $D\le 2H^4/h^2$. Apply (1) below $B=H^{(4+\varepsilon)/3}$ and sum the per-kernel bound above that cutoff. Both variable terms equal $H^{(4-2\varepsilon)/3}$ there. Summing dyadically proves the theorem.

## Every represented kernel has infinitely many admissible pairs

Take one admissible pair of kernel $D$ and its point $P$ above. The duplication formula gives

$$
x(2P)=\frac{(r^4-s^4)^2}{4r^2s^2h^2}.
$$

In lowest terms the numerator is exactly $((r^4-s^4)/2)^2$ and the denominator is $(rsh)^2$. Indeed $h$ is odd, $\gcd(r^4-s^4,rs)=1$, and an odd common prime of $r^4-s^4$ and $h$ would divide both $2r^4$ and $2s^4$. Thus the multiplicative abscissa height of the double of the point supplied by the seed satisfies

$$H_x(2P)\ \ge\ \left(\frac{r-s}{2}(r+s)(r^2+s^2)\right)^2
 \ >\ (r+s)^2(r^4+s^4)=(r+s)^2Dh^2,$$

since $r-s\ge2$ and $(r^2+s^2)^2>r^4+s^4$. [Exact duplication checks](../scripts/odd_quartic_multiples.gp)

A prime divisor of $r>1$ divides the denominator and is coprime to the numerator. Thus $2P$ is nonintegral. Nagell–Lutz on the integral equation shows $P$ has infinite order. The usual 2-isogeny descent homomorphism sends $P$ to its abscissa squareclass $[D]$, which is also the class of every odd multiple $nP$. Write $x(nP)=D(a/b)^2$ with $a,b$ positive and coprime. The curve equation gives $a^4+b^4=Dz^2$ with rational $z$, necessarily integral by squarefreeness of $D$. Since $D$ is even and $D\equiv2\bmod3$, both $a,b$ are odd and prime to three. Ordering them gives an admissible pair apart from the single possible equal slope. Each pair has at most four preimages, from the two reciprocal slopes and the two ordinates. Since $\log\max(a,b)=n^2\widehat h(P)+O(1)$, there are $\gg_D\sqrt{\log H}$ such pairs through height $H$. [Nagell–Lutz, Theorem 5.9](https://www.mat.uc.cl/~roberto.villaflor/pdf2/teach/AulasIMPA/Notes_IMFEC.pdf#page=37) · [Abscissa homomorphism, Lemma 25.4](https://math.mit.edu/classes/18.782/2023sp/LectureNotes25.pdf#page=5)

In fact every represented $D$ has infinitely many pairs satisfying $W\ll_D r^4/\sqrt{\log r}$. The cubic $x^3+D^2x$ has only one real root, so $E_D(\mathbf R)$ is a circle. Translation by $2P$ is an irrational rotation. For each convergent denominator $q$ of its rotation angle, the first $q$ iterates of $P$ are an $O(1/q)$-net: replacing the angle by its convergent moves those iterates by at most $1/q$. Near a real point of abscissa $D$, the slope $\sqrt{x/D}$ varies smoothly with nonzero derivative. By targeting a small interval offset from this point by a fixed multiple of the mesh, we obtain unequal slopes with $|a/b-1|\ll_D 1/q$ and $\log\max(a,b)\ll_D q^2$. Now $rs(r-s)(r+s)\ll_D r^4/q$. This gives the stated logarithmic loss. A fixed positive exponent loss would require controlling the linear radical on the much smaller set with $W<r^{4-\varepsilon}$. [Earlier fixed-kernel construction at $D=626$](08-round135-improvements-and-qcurve.md)

## A bound across all heights for prescribed repeated primes

Write $\Phi=AF$, $L_0=(A/J)h$, and $[n]_{\bar S}$ for the part of $n$ outside a finite set $S$ of rational primes. For every $\eta>0$ the **total** number of admissible pairs with $[\Phi]_{\bar S}<r^{6-\eta}$ is at most $C_\eta^{\,1+|S|}$. In particular the sizes of the individual primes never enter the bound.

Use the eight forms $X,Y,X-Y,X+Y,X-\zeta Y$ for $\zeta^4=-1$. At an odd prime of $S$ at most one factor can be a nonunit, since the finite nonzero marks are distinct modulo odd primes and the pair is primitive. Select that form with a unit coordinate giving determinant of absolute value one, or use $X,Y$ if all are units. At $2\in S$, select the higher-valuation one of $X\pm Y$ with $Y$. This costs a factor of four because $v_2(F)=1$ and the lower valuation of $r\pm s$ is one. At infinity take $X$ and the form giving $m=\min(s,r-s)$. Since $A\ge(3/4)r^3m$ and $F\ge r^4$, the resulting unnormalized product is at most $(16/3)[\Phi]_{\bar S}/r^6$. The Euclidean height of the point is $\sqrt{r^2+s^2}$. Above a height depending only on $\eta$, normalization therefore gives the hypothesis of Evertse's quantitative Subspace Theorem with exponent loss $\min(\eta/2,1/2)$. All form heights and coefficient degrees are bounded absolutely, and there are at most $2\cdot8^{|S|}$ selections. Evertse bounds the number of rational lines for each selection by an exponential in $1+|S|$. Each line contains at most one primitive positive pair. The small heights contribute an absolute-in-$S$ term. [J.-H. Evertse, inequality (1.3) and Theorem (i), pp. 227–228](https://www.numdam.org/item/CM_1996__101_3_225_0.pdf#page=5)

Consequently the number of exceptions over **all heights** with $\operatorname{rad}(L_0)\le Y$ is $O_{\varepsilon,\theta}(Y^{1+\theta})$ for every $\theta>0$. Take $S$ to be the prime divisors of $L_0$. Then $[\Phi]_{\bar S}=[JDh]_{\bar S}\le JDh=W\sqrt F<\sqrt2\,r^{6-\varepsilon}$. Use the preceding result with $\eta=\varepsilon/2$, and sum $C_\eta^{1+\omega(n)}\ll_{\eta,\theta}n^\theta$ over squarefree $n\le Y$. An unbounded exceptional sequence would require the radicals of its repeated factors to go to infinity. The height count still admits such a sequence. [Independent obstructions on the quartic kernel](21-moving-kernel-descent.md)
