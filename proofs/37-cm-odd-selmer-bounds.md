# Odd Selmer bounds for the congruent-number twists

Let $d$ be a positive squarefree integer and let $E$ be either $C_d\colon y^2=x^3-d^2x$ or $A_d\colon y^2=x^3+4d^2x$. For $p=3,5$ and every $\epsilon>0$,
$$
 \#\Sha(E/\mathbf Q)[p]\le \#\operatorname{Sel}_p(E/\mathbf Q)
 \ll_{p,\epsilon}d^{\,2-2/p+\epsilon}.
$$
The exponents are $4/3$ at 3 and $8/5$ at 5. The bound holds at every rank, including when $p\mid d$. The same exponents work for $\operatorname{rad}N_E$ since every odd prime dividing $d$ is bad. The quotient of $C_d$ by $(0,0)$ is $A_d$. The isogeny and its dual compose to multiplication by two, hence identify the odd Selmer groups and the odd primary parts of $\Sha$. We work on $C_d$.

## The field of one torsion point

Put $K=\mathbf Q(i)$, $V=C_d[p]$ and $L=\mathbf Q(V)$. Gaussian multiplication $[i](x,y)=(-x,iy)$ makes $V$ free of rank one over $\mathbf Z[i]/p$. The image over $K$ lies in its unit group, the Cartan subgroup. Complex conjugation acts on this subgroup by Gaussian conjugation. Two good split primes certify the full Cartan image for $C_1$.

* At 3 the Cartan is $\mathbf F_9^\times$. The trace at 17 is two, so the Frobenius polynomial is $X^2+X+2\bmod3$. It is irreducible and a root has fourth power $-1$ by its norm. It generates the Cartan of order eight.
* At 5 the Cartan consists of diagonal matrices in the basis of the two Gaussian eigenlines. The trace at 37 is $-2$, giving eigenvalues 1 and 2 modulo five. This Frobenius and its complex conjugate generate both factors of $\mathbf F_5^\times\times\mathbf F_5^\times$.

The full image over $\mathbf Q$ is the Cartan extended by conjugation, of order 16 at 3 and 32 at 5. Every twist has this same image. Indeed twisting multiplies each matrix by a sign and preserves the image modulo $\{\pm I\}$. An element with base image $[i]$ still squares to $-I$ on the twist.

At 3 take the orbit of all eight nonzero points. At 5 take the orbit of the eight nonzero points on the two Gaussian lines. Both orbits span $V$. Fix $P$ in the chosen orbit and write $T=\mathbf Q(P)$ and $F=\mathbf Q(x(P))$. The eight points form four opposite pairs, so $[T:\mathbf Q]=8$ and $[F:\mathbf Q]=4$. With $u=x(P)/d$ the two towers are
$$
 F=\mathbf Q(u),\qquad T=F\big(\sqrt{d(u^3-u)}\big),\qquad
 \begin{cases}
  3u^4-6u^2-1=0 & (p=3),\\
  5u^4-2u^2+1=0 & (p=5).
 \end{cases}
$$
The first polynomial is the third division polynomial after scaling. For the second, $[2]P=\pm[i]P$ on the Gaussian lines, so duplication gives $(u^2+1)^2=-4u^2(u^2-1)$. Thus $F$ is fixed as $d$ varies. At 3 the full torsion field is $L=T(i)$ since $P,[i]P$ form a basis, and $[L:T]=2$. At 5 already $i\in F$ by $5u^2=1\pm2i$, and $T$ is the field of one Gaussian line over $K$. [Exact field and Frobenius checks](../scripts/cm_odd_torsion.gp)

## Descent to the octic class group

Restrict $H^1(\mathbf Q,V)$ to $T$ and pair with $P$ by the Weil pairing. This injects into $T^\times/T^{\times p}$. Indeed a class in the kernel restricts over $L$ to a homomorphism whose image pairs trivially with $P$. Equivariance gives the same for every conjugate of $P$. They span $V$, so this restriction vanishes. Inflation contributes zero because $p\nmid[L:\mathbf Q]$. [Schaefer–Stoll, §§3–4](https://www.mathe2.uni-bayreuth.de/stoll/papers/p-descent-long.pdf)

Let $S$ contain the primes of $T$ above $2pd$. Outside $S$ good reduction makes the Selmer classes unramified, so their Kummer representatives have valuation divisible by $p$. The $S$-unit exact sequence bounds their number by $p^{8+|S|}\#\mathrm{Cl}(T)[p]$. Here the $S$-class group is a quotient of the ordinary class group, and taking a quotient of a finite abelian group can only decrease the dimension modulo $p$. Since $|S|\le8(\omega(d)+2)$, the unit factor is $\ll_{p,\epsilon}d^\epsilon$.

Let $\Delta$ be the absolute norm of the relative discriminant of $T/F$. At each $q\mid d$ away from $2p$, $F$ and the base point field are unramified by good reduction. At each $v\mid q$ the base quadratic character acquires tame ramification from the twist by $d$. Every such $v$ contributes discriminant exponent one, and their norms multiply to $q^4$. At $q\nmid 2pd$ the tower is unramified. The local squareclass groups of the fixed completions $F_v$ above $2p$ are finite, bounding their discriminant factors even when $2p$ and $d$ have a common divisor. Consequently $\Delta\asymp_p d^4$ and $|D_T|=|D_F|^2\Delta$.

## Small split primes for every twist

In the fixed field $\mathbf Q(C_1[p])$ choose the conjugacy class of complex conjugation at $p=3$, and that of $\operatorname{diag}(1,-1)$ in the Gaussian basis at $p=5$. The latter element is the square of $\operatorname{diag}(1,2)$. In each case **both** eigenspaces of the chosen element contain points of the eight-point orbit. Thus for every prime $q\nmid 2pd$ in this class the twisted Frobenius fixes an orbit point, for either value of the twist character. It gives an unramified degree-one prime $w$ in $T$. The prime below $w$ in $F$ splits in $T/F$, since that extension is quadratic and the relative residue degree is one.

Fix $0<\delta<1/(2p)$. Chebotarev in the fixed field supplies $\gg_{p,\delta}\Delta^\delta/\log\Delta$ such rational primes up to $\Delta^\delta$ for large $d$, even after removing the $O(\log(2d))$ divisors of $2pd$. Choose one $w$ per rational prime. Each has the required norm and is unramified. The only proper intermediate field of $T$ containing $F$ is $F$ itself, and a single factor of a split prime is never extended from $F$. Thus the small-prime lemma of Ellenberg–Venkatesh applies with relative degree two and with $M$ equal to the number of chosen primes. It gives
$$
 \#\mathrm{Cl}(T)[p]\ll_{p,\eta}|D_T|^{1/2+\eta}/M
 \ll_{p,\delta,\eta}\Delta^{1/2+\eta-\delta}\log\Delta
 \qquad(\eta>0).
$$
Taking $\delta$ arbitrarily close to $1/(2p)$ gives the asserted exponent $4(1/2-1/(2p))$. The Selmer exact sequence gives the inequality for $\Sha[p]$. [Ellenberg–Venkatesh, §2.3, Lemma 3 on p. 6](https://math.stanford.edu/~akshay/research/sch.pdf#page=6)

## Every fixed odd prime in the Gaussian family

Lozano-Robledo's Theorem 1.2(4) gives the full Cartan normalizer for $j=1728$ at every odd $p$, including $p\mid d$. For $p\equiv1\bmod4$, the union of the two punctured Gaussian axes is a spanning orbit of size $n=2(p-1)$. For $p\equiv3\bmod4$, the nonsplit Cartan is transitive on all $n=p^2-1$ nonzero points. Each orbit is stable under negation. Its point field is quadratic over its opposite-pair field, which is fixed as $d$ varies. Away from $2p$, each prime $q\mid d$ has relative discriminant norm contribution $q^{n/2}$. The fixed completions above $2p$ contribute bounded factors. Thus $\Delta\asymp_p d^{n/2}$. [Lozano-Robledo, Theorem 1.2(4)](https://arxiv.org/pdf/1809.02584#page=3)

The split Cartan contains $\operatorname{diag}(1,-1)$, with both axes in the orbit. In the inert case complex conjugation has both eigenvalues on the nonzero-point orbit. The fixed-field Chebotarev argument above therefore applies to either sign at every $p$. The CM image has order prime to $p$, so the spanning-orbit injection and the $S$-unit estimate apply with $n$ in place of eight. At every rank they give
$$
 \#\operatorname{Sel}_p(C_d)\ll_{p,\epsilon}
 d^{\,n(p-1)/(4p)+\epsilon}.
$$
The implied constant depends on $p$. At $p=3$, the determinant twist links two different Selmer groups in a single octic class group. [Joint estimate for $d$ and the squarefree part of $3d$](39-paired-three-selmer-groups.md)

## Comparison at analytic rank zero

For odd $d$ with $L(C_d,1)\ne0$, Burungale–Flach prove the full BSD order formula for this rational CM curve, including its 2-part. Tunnell's Theorem 3 and his local factors in §3 then give
$$
 \#\Sha(C_d/\mathbf Q)=\bigl(a(d)/2^{\omega(d)}\bigr)^2,\qquad
 a(d)=R_{32}(d)-R_8(d)/2,
$$
where $R_k(d)$ counts integer triples satisfying $x^2+2y^2+kz^2=d$. Each fixed $z$ leaves a positive integer represented by the norm on $\mathbf Z[\sqrt{-2}]$. The number of representations is at most twice its divisor count, by unique factorization of ideals and the two units. Summing over $O(\sqrt d)$ choices gives $|a(d)|\ll_\epsilon d^{1/2+\epsilon}$. Hence $\#\Sha(C_d/\mathbf Q)\ll_\epsilon d^{1+\epsilon}$ on this analytic rank-zero subfamily, also bounding the full odd order on $A_d$. The all-rank result above controls the subgroup killed by $p$. In particular it still applies to represented kernels of positive Mordell–Weil rank, for which the central value vanishes. [Burungale–Flach, Corollary 2 and its specialization to $\mathbf Q$ on p. 5](https://arxiv.org/pdf/2206.09874#page=5) · [Tunnell, Theorem 3 and §3, pp. 328–330](https://sites.math.rutgers.edu/~zeilberg/EM22/JT1983.pdf#page=7)

## The non-CM benchmark with two varying parameters

On the progression $b=227+256j$ of Note 9, fix the benchmark curve $H=B^{(d)}$. Let $m$ be a nonzero signed odd squarefree twisting parameter, $p$ an odd prime, $n=p^2-1$, and $M$ the product of primes dividing $m$ outside $2\cdot13\cdot29\cdot p d$. Then
$$
 \#\operatorname{Sel}_p(H^{(m)})\ll_{H,p,\epsilon} M^{\,n(p-1)/(4p)+\epsilon}.
$$
With both parameters varying one also has the unconditional bound
$$
 \#\operatorname{Sel}_p(H^{(m)})\ll_{p,\epsilon}
 (2dM)^\epsilon d^{3n/8}M^{n/4}.
$$
At 3 the fixed-curve exponent is $4/3$ and this first uniform bound has powers $d^3M^2$. At 5 the corresponding quantities are $24/5$ and $d^9M^6$. Taking the relative class group below improves the uniform powers to $d^2M^2$ and $d^6M^6$ respectively.

Indeed Note 31 gives the full residual image $\mathrm{GL}_2(\mathbf F_p)$ for the benchmark witnesses. The base and all its quadratic twists have the same image, since twisting preserves the quotient by $\{\pm I\}$ and a matrix squaring to $-I$ still does so after twisting. All nonzero points form one orbit. Their point field $T$ has degree $n$ and the field $F$ of an opposite pair has degree $n/2$. Scaling $x$ by $m$ leaves $F$ fixed for this $H$. The same descent injects into $T^\times/T^{\times p}$ because the central $-I$ kills $H^1(\mathrm{GL}_2(\mathbf F_p),V)$, as shown in Note 31. The unit contribution from primes over $2\cdot13\cdot29\cdot pdM$ is $\ll_{p,\epsilon}(2dM)^\epsilon$. [Note 31, residual image and one-point descent](31-odd-selmer-torsion-field.md)

At a fresh prime dividing $M$, tame scalar inertia acts freely in pairs on the points and trivially on the opposite pairs. At a prime $\ell\mid d$, $\ell\nmid 2\cdot13\cdot29\cdot p$, inertia on $H[p]$ has order four with square $-I$. To see this, the displayed equation in Note 9 for $H$ has $v_\ell(a_2)\ge2$, $v_\ell(a_4)=3$, and $a_1=a_3=a_6=0$. Over the maximal unramified field adjoin $\pi$ with $\pi^4=\ell$ and scale $x=\pi^6X$, $y=\pi^9Y$. The reduced equation is $Y^2=X^3+cX$ with $c\ne0$. A generator sends $\pi$ to $i\pi$, inducing an automorphism whose square is negation. Good reduction identifies the prime-to-$\ell$ torsion with that of the special fiber. Multiplication by a quadratic character preserves the square of this generator even when $\ell\mid m$. Its orbits have length four on points and two on opposite pairs. The tame discriminant exponent is the degree minus the number of inertia orbits. At the fixed primes $2,13,29,p$ the different bound from Note 31 is uniform since the degree of the normal closure is bounded in terms of $p$. Consequently
$$
 |D_T|\asymp_p d^{3n/4}M^{n/2},\qquad
 |D_F|\asymp_p d^{n/4},\qquad
 \Delta=\mathrm N_{F/\mathbf Q}\mathfrak D_{T/F}\asymp_p d^{n/4}M^{n/2}.
$$
The class-number bound $h_T\ll_{p,\epsilon}|D_T|^{1/2+\epsilon}$ proves the uniform estimate. For fixed $H$, complex conjugation has eigenvalues $1,-1$ on $H[p]$. Either twist sign therefore fixes a nonzero point. The split-prime argument above with $X=\Delta^\delta$, $\delta<1/(2p)$, gives the fixed-curve estimate. [Note 9, equations and reduction data](09-quartic-twist-and-bennett-skinner-frey.md) · [Non-CM field-discriminant check](../scripts/cm_odd_torsion.gp)

The involution of $T/F$ sends $P$ to $-P$. By naturality of the Weil pairing it sends each Kummer image to its inverse. Taking the minus part of the $S$-unit argument therefore bounds the class-group contribution by $\#\mathrm{Cl}(T/F)[p]$, where the relative group is the kernel of the ideal norm. Indeed passage to the $S$-class quotient can only reduce the dimension of the minus part modulo $p$, since $2$ is a unit on the $p$-primary groups. Lemma 2.4 of Lemke Oliver–Wang–Wood bounds this contribution by $\Delta^{1/2+\epsilon}|D_F|^{1/2+\epsilon}$ for a relative quadratic extension. Substitution of the discriminants gives the uniform estimate
$$
 \#\operatorname{Sel}_p(H^{(m)})\ll_{p,\epsilon}(2dM)^{n/4+\epsilon},\qquad M\ge1 .
$$
The estimate includes twists with no fresh prime. [Lemke Oliver–Wang–Wood, §2, Lemma 2.4](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6AABE169B5BA8192FE036455DE4F806F/S2050508625000009a.pdf#page=8)

One can quantify a range in which the split-prime saving is uniform. Set $L_0=\mathbf Q(H[p])$ and $g=|\mathrm{GL}_2(\mathbf F_p)|$. The same inertia calculation on the regular representation gives $|D_{L_0}|\ll_p d^{3g/4}$. Thorner–Zaman's Theorem 1.1 therefore gives $\gg_p X/\log X$ primes in the conjugacy class of complex conjugation for $X\ge(2d)^{A_p}$ with some sufficiently large effective $A_p$. To check the exceptional-zero term, a real zero in Stark's interval $(1-1/(4\log|D_{L_0}|),1)$ must descend to a quadratic subfield of the Galois field $L_0$. Every quadratic character of $\mathrm{GL}_2(\mathbf F_p)$ kills the order-$p$ elementary matrices, hence factors through the determinant. The unique quadratic subfield is consequently the fixed quadratic subfield of $\mathbf Q(\mu_p)$ by the Weil pairing. Its zeta function has an effective zero-free neighborhood of 1 for fixed $p$. Outside Stark's interval even the adverse exceptional term leaves a fixed positive proportion of $\operatorname{Li}(X)$ once $A_p$ is sufficiently large, by $(1-\beta)\log X\gg_p1$. The two relative errors in Thorner–Zaman's formula can then be made smaller than $1/2$. [Thorner–Zaman, Theorem 1.1](https://arxiv.org/pdf/1803.02823#page=2) · [Stark's Lemma 10, statement and range in Wong, Remark 1.7](https://www.math.nsysu.edu.tw/~pjwong/stuff/StarkGBS.pdf#page=4)

In particular, for $M\ge(2d)^{A_{p,\epsilon}}$ with a sufficiently large exponent, $X=\Delta^\delta$ meets this threshold for $\delta$ sufficiently close to $1/(2p)$. Deleting the $O(\log(2dM))$ primes dividing the parameters costs a negligible fraction. Substituting the separated discriminants in the small-prime lemma gives
$$
 \#\operatorname{Sel}_p(H^{(m)})\ll_{p,\epsilon}
 (2dM)^\epsilon d^{\,3n/8-n/(8p)}M^{\,n/4-n/(4p)}
 \qquad\bigl(M\ge(2d)^{A_{p,\epsilon}}\bigr).
$$
The witness estimate $m_+\ll_\epsilon d^{1044+\epsilon}$ in Note 26 is an upper bound. Applying this last result to those witnesses requires a lower bound on their fresh part $M$. [Note 26, choice of the last prime](26-opposite-sign-benchmark-twists.md)

## The relative discriminant at 13 and 29

Let $\ell=13$ or $29$. An opposite pair $\{\pm P\}$ determines ramification in $T/F$ precisely when an inertia element sends $P$ to $-P$. Over the unramified splitting field the Tate representation has diagonal characters $\chi_p,1$. If $p\ne\ell$ and $\ell\nmid m$, inertia is unipotent of order dividing $p$. Hence $T/F$ is unramified at every place above $\ell$, in particular for $p=5,7$. If $p\ne\ell$ and $\ell\mid m$, choose inertia with twist sign $-1$. Its $p$th power acts as $-I$ on the twist, so every place above $\ell$ ramifies in $T/F$. If $p=\ell$ and $\ell\nmid m$, an inertia element with $\chi_p=-1$ negates the points on the Tate line $\mu_p$. Only this line can contribute, since inertia acts trivially on the quotient. Inertia is transitive on its nonzero opposite pairs and the decomposition group preserves the line, so the resulting prime of $F$ has residue degree one. Its relative ramification is tame quadratic, giving $v_\ell(\Delta)=1$. If $p=\ell\mid m$, the element with $\chi_p=-1$ still negates the Tate line. Indeed the ramified quadratic inertia character is $\chi_p^{(p-1)/2}$ and both 13 and 29 are $1\bmod4$. [Tate uniformization and the benchmark multiplicative fibers](31-odd-selmer-torsion-field.md)

For the CM family at 3 the transitive nonsplit Cartan excludes a rational 3-isogeny. Its full torsion field has degree 16, so it contains no cubic subfield. More generally, the mod-3 projective action of either family is unchanged under a quadratic twist, as is the action on opposite pairs. A resolvent obtained solely from that action is independent of the twist parameter. The moving quadratic extension $T/F$ records the remaining sign.
