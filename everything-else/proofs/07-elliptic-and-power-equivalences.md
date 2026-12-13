# Written Equivalences: Fixed Elliptic Curves Over Quadratic Fields, Reducible Cubic Slopes, Fourth-Power and Eighth-Power Tests, and Four-Term Progressions


---

## Integer abc on one fixed elliptic curve over quadratic fields

Let $E:y^2=x^3-x$ with identity $O$. For $R\ne O$ put $K=\mathbb Q(R)$ and $D_K=|\mathrm{disc}(K)|$, with $D_{\mathbb Q}=1$. Use the absolute canonical height normalized by $\widehat h(R)=\tfrac12 h(x(R))+O_E(1)$ and natural logarithms. Count the distinct denominator primes over $K$ by
$$N(R)=\frac{1}{[K:\mathbb Q]}\sum_{\mathfrak p:\ v_{\mathfrak p}(x(R))<0}\log \mathrm{Norm}(\mathfrak p).$$
Integral points have $N(R)=0$. This count uses the integral equation displayed above. Changes at a fixed set of primes change a truncated count by a bounded amount.

**The equivalence.** Ordinary integer abc is equivalent to the following assertion. For every $\epsilon>0$ there is one $C_\epsilon$ such that every $R\in E(\overline{\mathbb Q})\setminus\{O\}$ of degree at most two satisfies
$$ (1-\epsilon)\widehat h(R)\le N(R)+\tfrac12\log D_K+C_\epsilon. \tag{1}$$
The constant is uniform over the quadratic fields. For the implication to abc it already suffices to test doubles of points with rational abscissa in real quadratic fields. It also suffices to use imaginary quadratic fields alone. On points with nonzero rational trace, integer abc gives the stronger coefficient $1/4$. The coefficients $1/2$ on the whole curve and $1/4$ on the nonzero-trace class are each forced by explicit infinite sequences of integral points. Estimate (1) follows from [integer abc](00-effective-abc.md) by the forward direction.

The form of (1) is Vojta's bounded-degree height inequality with truncated counting for the divisor $O$. The argument below proves the equivalence on this curve using integer abc over $\mathbb Q$. Granville's homogeneous binary-form consequence of abc and his integral Pell examples are relevant precedents. [Vojta, *A more general abc conjecture*](https://swc-math.github.io/aws/1998/98Vojta.pdf) · [Granville, Proposition 1 and Theorem 1](https://dms.umontreal.ca/~andrew/PDF/hyperelliptics.pdf#page=6) · Related literature and prior-art scope

## Rational abscissae and the reverse implication

For coprime integers $a,b$ with $b>0$, set $H=\max(|a|,b)$, $C=a(a-b)(a+b)$ and assume $C\ne0$. Let $\operatorname{sf}(k)$ denote the positive squarefree part of $|k|$, and $\operatorname{rad}(k)$ the product of its distinct prime divisors. Signed integer abc is equivalent to the four-point bound
$$ \operatorname{rad}(bC)\gg_\eta H^{2-\eta}\quad\text{for every }\eta>0. \tag{2} $$
In one direction apply abc to the primitive signed relation $b^2+(a^2-b^2)=a^2$. In the other direction start with a primitive addition $a+b=c$ with $a>b>0$, use (2), and remove the extra factor $a-b$ at a cost at most $c$. Here $H$ and $c$ differ by a factor at most two. The case $a=b=1$ is bounded. Lean equivalence for all primitive signed inputs

Every quadratic point with $R+\bar R=O$ has $x(R)=a/b\in\mathbb Q$. Conversely such a slope gives a point over $K=\mathbb Q(\sqrt{bC})$, since $y^2=C/b^3$. For odd $p\mid b$, every prime over $p$ contributes to $N$, with total weight $\log p$ if $p$ is unramified and $\tfrac12\log p$ if it ramifies in the quadratic field. Since $\gcd(b,C)=1$, the ramified odd denominator primes are precisely those dividing $\operatorname{sf}(b)$. The quadratic discriminant differs from the signed squarefree radicand only by a possible factor of four. It follows that
$$ N(R)+\tfrac12\log D_K
 =\log\operatorname{rad}(b)+\tfrac12\log\operatorname{sf}(C)+O(1). \tag{3}$$
The bounded error can be taken uniformly, including at 2. As $\operatorname{rad}(C)\le\sqrt{|C|\operatorname{sf}(C)}$ and $|C|\le 4H^3$, (2) gives $(\tfrac12-\eta)\log H\le N(R)+\tfrac12\log D_K+O_\eta(1)$. This proves (1) at trace zero after rescaling the allowance.

Conversely, test (1) at $R'=2R$. With $U=(a^2+b^2)^2$ and $V=4ab(a^2-b^2)$, one has
$$ x(R')=U/V,\qquad U\pm V=(a^2\pm2ab-b^2)^2. $$
An odd prime dividing $V$ divides exactly one of $a,b,a-b,a+b$ and cannot divide $a^2+b^2$. The gcd of $U,V$ is 1 for opposite parities and 4 when $a,b$ are both odd. Thus the reduced signed numerator of $x(R')$ and its sum and difference with the reduced denominator are all squares in absolute value. Formula (3) at $R'$ becomes
$$ N(R')+\tfrac12\log D_{\mathbb Q(R')}=\log\operatorname{rad}(bC)+O(1). $$
Also $\widehat h(R')=4\widehat h(R)=2\log H+O(1)$. This gives (2). For $a>b>0$, the radicand $bC$ is positive. Replacing $a$ by $-a$ makes it negative and preserves $H$, $|bC|$, and the absolute reduced factors. The rational points of $E$ are the identity and the three points with $y=0$. A displayed nonbranch slope therefore gives a genuine quadratic point. Its double has the same field since $U/V$ is never $0$ or $\pm1$ at such rational inputs, as the square formulas show. This proves both field-sign restrictions. Duplication for the elliptic group operation in Lean · [Mordell–Weil group of the fixed curve](https://www.lmfdb.org/EllipticCurve/Q/32/a/3)

Equivalently (3) gives a two-variable integer target for the remaining proof,
$$ H^{1-\eta}\ll_\eta \operatorname{rad}(b)^2\operatorname{sf}\!\big(a(a-b)(a+b)\big). \tag{4}$$
As the duplication argument shows, it would suffice to prove (4) on the inputs where all three absolute factors of the cubic are squares. There the entire right side is the square of the radical of the denominator. The forward implication now applies at unrestricted heights by [integer abc](00-effective-abc.md).

## Points whose conjugates do not sum to the identity

The rational group is $E[2]$. Thus for every remaining quadratic $R$ its trace is $T=(e,0)$ with $e=0,1,-1$. The line through $T$ and $R$ has a rational slope $u=a/b$, since its third intersection is $\bar R=T-R$. The vertical case has rational abscissa and was already treated. Put $z=x(R)-e$ and $c_e=3e^2-1\ne0$. Then
$$z^2-(u^2-3e)z+c_e=0,\qquad F_e(a,b)=(a^2-3eb^2)^2-4c_e b^4.$$
Consequently $K=\mathbb Q(\sqrt{F_e(a,b)})$. The abscissa is integral above every odd prime $p\nmid b$. At odd $p\mid b$ the discriminant is a nonzero square modulo $p$, so $p$ splits. The two roots for $z$ have valuations $-2v_p(b)$ and $2v_p(b)$ since $c_e$ is a unit. Exactly one prime over $p$ contributes a denominator. Thus $N(R)=\tfrac12\log\operatorname{rad}(b)+O(1)$. The identity $u^2=z+3e+c_e/z$ is a fixed map of degree two on the projective line, giving $h(u)=h(z)+O(1)=2\widehat h(R)+O(1)$ by the height formula for a rational map.

The binary form $b F_e(a,b)$ has five distinct geometric zeros. From integer abc it follows that its radical is $\gg_\eta H^{3-\eta}$. This is an instance of Granville's homogeneous bound. An explicit Belyi map also proves this special case. Take $f_e(u)=(u^2-3e)^2/(4c_e)$ and $g(z)=z^8(9-8z)$. The finite critical values of $f_e$ lie in $\{0,9/8\}$, and $g$ takes $0,9/8,1$ to $0,0,1$. Its derivative is $72z^7(1-z)$. The degree-36 composition has all its critical values in $\{0,1,\infty\}$, and the five marked zeros lie above that set. Riemann–Hurwitz gives 38 distinct geometric points above the three target marks. Removing the five marked points leaves a rational divisor of degree 33, whose primitive homogeneous polynomial has value $O(H^{33})$. The abc bound at the image, whose height is $36\log H+O(1)$, gives the stated exponent after removing this extra factor. A source at a preimage of a mark belongs to a fixed finite set. [Granville, Proposition 1](https://dms.umontreal.ca/~andrew/PDF/hyperelliptics.pdf#page=6)

Since $|F_e|\ll H^4$ and $\operatorname{rad}(F_e)\le\sqrt{|F_e|\operatorname{sf}(F_e)}$, this yields
$$ (1-\eta)\log H\le\log\operatorname{rad}(b)+\tfrac12\log D_K+O_\eta(1).$$
Division by two gives (1) with coefficient $1/4$ for these three trace classes. The finitely many rational points and exceptional inputs fit in the additive constant. This completes the forward implication for all points of degree at most two.

## The coefficients and the height allowance

On the trace-zero class Pell's equation gives infinitely many integral quadratic points with $\widehat h(R)-\tfrac12\log D_K\ge\tfrac12\log\widehat h(R)-O(1)$. Consequently the coefficient $1/2$ cannot be reduced, and the additive constant alone cannot replace the positive height allowance. Construction and logarithmic lower bound

For nonzero trace take $e=0$ and positive integers $w,v$ with $w^2-2v^2=-1$, and put $u=w+1$. The two factors of $F_0(u,1)=u^4+4$ are $(u-1)^2+1=2v^2$ and $G=(u+1)^2+1$. Thus $D_K\le 8G\ll u^2$. The roots $z$ of $z^2-u^2z-1=0$ give integral $R=(z,uz)$ of trace $(0,0)$ with $\widehat h(R)=\tfrac12\log u+O(1)$. For $u\ge2$ the discriminant $u^4+4$ lies strictly between $u^4$ and $(u^2+1)^2$. This gives genuine quadratic points with $N(R)=0$. Any fixed coefficient below $1/4$ fails for sufficiently small $\epsilon$.

The nonzero-trace endpoint also requires a growing error. Set $w+v\sqrt2=(1+\sqrt2)(3+2\sqrt2)^{6k}$ for $k\ge0$. At $k=0$, $G=(w+2)^2+1=10$. Write $(3+2\sqrt2)^6=1+5V$, with $V\equiv2\sqrt2\bmod5$. Increasing $k$ by $t5^j$ changes $G$ modulo $5^{j+2}$ by $4t5^{j+1}$: the rational coefficient of $(w+v\sqrt2)V$ is $4\bmod5$, and $2(w+2)=1\bmod5$. By choosing one digit at a time one obtains $5^{2s}\mid G$ for some $k<5^{2s-1}$. These indices are unbounded. Now $D_K\le 8G/5^{2s}$ and $\log u=O(k+1)$. Hence along an infinite sequence
$$ \widehat h(R)-\tfrac14\log D_K\ \ge\ \tfrac14\log\widehat h(R)-O(1).$$
Granville used Pell equations to establish sharpness of the main exponent for integral arguments when the polynomial has a quadratic factor. The congruence lifting here gives the stated logarithmic lower bounds for the height error. [Granville, pp. 6–7](https://dms.umontreal.ca/~andrew/PDF/hyperelliptics.pdf#page=6)

The field splitting, trace and height arguments are written proofs. The companion Lean module proves the four-mark equivalence for signed integer abc and algebraic identities for the actual group operation. The independent computation below checks quadratic prime ideals and field discriminants directly. Generalization to fixed rank-zero curves · Lean scope · Arithmetic verifier · Output


---

## Algebraic certificates for the quadratic-point reduction

For $E:y^2=x^3-x$, the module verifies the following statements with the archive's signed integer abc proposition and Mathlib's ordinary prime radical.

* `integerABC_iff_signedFourMarks` gives the full equivalence of signed integer abc with the four-mark estimate on every primitive signed $[A:B]$ off $AB(A-B)(A+B)=0$. Its precise bound is $\max(|A|,|B|)^2\le K_\epsilon\operatorname{rad}(|AB(A-B)(A+B)|)^{1+\epsilon}$ with one uniform constant at every $\epsilon>0$. Sorted positive absolute values give the reduction to the verified round-18 four-point theorem. No abc assumption enters the equivalence.
* `duplicate` verifies that the tangent slope $(3x^2-1)/(2y)$ gives abscissa $(x^2+1)^2/[4x(x^2-1)]$ whenever $y\ne0$ in a characteristic-zero field. `common_prime` proves that any prime dividing both $(A^2+B^2)^2$ and $4AB(A-B)(A+B)$ is 2 for coprime $A\ge B$ in the naturals. Taking absolute values and interchanging $A,B$ changes neither the gcd nor the possible common primes. For opposite parity the numerator is odd, so the exact gcd is 1. For both odd, $A^2+B^2\equiv2\pmod8$ and the denominator is divisible by 4, so the exact gcd is 4.
* `trace_quadratic` applies to every root $e^3=e$, hence to $e=0,1,-1$. Put $u=y/(x-e)$ and $z=x-e$, with $x\ne e$. It gives $z^2-(u^2-3e)z+3e^2-1=0$. `discriminant` gives $(2z-u^2+3e)^2=u^4-6eu^2+4-3e^2$. `quartic_factors` verifies $u^4+4=(u^2-2u+2)(u^2+2u+2)$.
* `pell_properties` checks the norm-one recurrence for $(3+2\sqrt2)^{n+1}=a+b\sqrt2$, together with even $b$ and $b\ge n+2$. `nonsquare_radicand` proves $b^2+1$ is never square for positive $b$, and `pell_curve` shows $(a^2,2ab\sqrt{b^2+1})$ lies on $E$. Thus the integral coordinates supply the algebraic part of the discriminant-coefficient sharpness family. Height and discriminant proof

The formalization covers the coordinate, support, Pell and four-mark statements. The identification of the rational trace with a rational 2-torsion point, the height inequalities over quadratic fields, and the 5-adic digit argument are separate written steps. `double_point` (declared in namespace `ABCFanout.TraceTwo`) certifies the abscissa of Mathlib’s actual double of a nonsingular affine point with nonzero ordinate.

Run `python3 -B replay.py` for the integer controls and an isolated strict compile and kernel replay of all five modules. Outside the archive, set `MATHLIB_DIR` to the pinned built checkout and put Lean 4.32.0 on PATH. [Lean source](../lean/TraceTwo.lean) · Receipt


---

## Ordinary integer abc on the curve $y^2=x^3+1$

Let $E:y^2=x^3+1$ with identity $O$. Write $\widehat h(R)=\tfrac12 h(x(R))+O_E(1)$ for the absolute canonical height, using natural logarithms. For $R\ne O$ let $K=\mathbb Q(R)$ and define

$$N(R)=\frac{1}{[K:\mathbb Q]}\sum_{\mathfrak p:\ v_{\mathfrak p}(x(R))<0}\log\operatorname{Norm}\mathfrak p.$$

This counts the primes in the denominator of $x(R)$ once, normalized by field degree. Let $D_K$ be the absolute field discriminant, with $D_{\mathbb Q}=1$.

**Equivalence.** The ordinary integer abc conjecture is equivalent to the following assertion. For every $\varepsilon>0$ there is one $C_\varepsilon$ such that at every point of degree at most two on $E$, other than $O$,

$$(1-\varepsilon)\widehat h(R)\le N(R)+\tfrac12\log D_K+C_\varepsilon. \tag{1}$$

For the implication to integer abc it suffices to prove (1) at the doubles of the following points alone. For each positive rational $t\ne2$, take either square root at

$$x(P)=-\frac{t^3+4}{3t^2},\qquad y(P)^2=x(P)^3+1.$$

All these points and their doubles lie in imaginary quadratic fields. This is a fixed-curve form of the height problem, motivated by Claude’s cofactor construction. The implication from [integer abc](00-effective-abc.md) now gives the inequality on this family. A related equivalence on $y^2=x^3-x$ appeared earlier on the board. The proof here uses the degree-three function above to recover any primitive integer addition, even though only one root of $x^3+1$ is rational. Earlier equivalence · Claude’s cofactor points · Independent audit

## The integer reduction

For coprime integers $a,b$ with $b>0$, put $H=\max(|a|,b)$ and $F=a^3+b^3\ne0$. Another equivalent statement, for every $\eta>0$, is

$$\operatorname{rad}(|bF|)\gg_\eta H^{2-\eta}.\tag{2}$$

Assuming integer abc, apply it to the primitive signed addition of the cubes with result $F$ and take absolute values. The maximum of the three absolute entries is at least $H^3$, and $\operatorname{rad}(|a|)\le H$. Decreasing the abc allowance as needed gives (2). The possible zero $a=0$ gives only $b=1$.

Conversely, given coprime positive $A,B$ with $A+B=C$, set $t=A/B$, $H_0=\max(A,B)$,

$$U=-(A^3+4B^3),\qquad V=3A^2B,\qquad d=\gcd(|U|,V).$$

Here $d\mid12$. A prime of $B$ cannot divide $U$. A prime of $A$ dividing $U$ is 2, and if $A$ is even then $v_2(U)=2$. Any remaining common prime must come from the factor 3 of $V$ and then has valuation at most one in the gcd. Thus $H_0^3/12\le H(U/d,V/d)\le 5H_0^3$. The polynomial identity

$$V(U^3+V^3)=-3A^2B(A^3-8B^3)^2(A^3+B^3)$$

follows by expanding $(z+4)^3-27z^2=(z-8)^2(z+1)$. For $t\ne2$, the radical at the reduced image therefore satisfies

$$
\operatorname{rad}\bigl(|(V/d)((U/d)^3+(V/d)^3)|\bigr)
\le 3\operatorname{rad}(ABC)\,|A^3-8B^3|\,(A^2-AB+B^2)
\ll H_0^5\operatorname{rad}(ABC).
$$

A lower bound $H^{2-\eta}$ at these images gives $\operatorname{rad}(ABC)\gg_\eta H_0^{1-3\eta}$ and hence ordinary abc after choosing $\eta$ for each requested exponent. The omitted $t=2$ gives just $(2,1,3)$. This calculation is the part of the proof that recovers arbitrary primitive additions.

## The degree-three map is a classical isogeny

Write $Q=(t,v)$ with $v^2=t^3+1$ and choose $u$ with $u^2=-3$. The classical degree-three isogeny with kernel $O,(0,1),(0,-1)$ maps $E$ to $Y^2=X^3-27$ by
$$
(X,Y)=\left(\frac{t^3+4}{t^2},\frac{t^3-8}{t^3}v\right).
$$
Scaling these two coordinates by $1/u^2$ and $1/u^3$ identifies the target with $E$. The composite $\psi$ has abscissa $g(t)$. Its pullback on the invariant differential is multiplication by $u$, as follows by differentiating $g$. This identifies $\psi$ with complex multiplication by $\sqrt{-3}$ for this choice of sign. The doubles used above are consequently $R=[2]\psi(Q)$, up to sign, and their canonical heights satisfy the exact identity $\widehat h(R)=12\widehat h(Q)$. For $t=A/B>0$, $t\ne 2$, the input field is $\mathbb Q(\sqrt{B(A^3+B^3)})$ and the output field is $\mathbb Q(\sqrt{-3B(A^3+B^3)})$. The isogeny explains the fixed field twist and the height multiplier. A lower bound for the denominator and discriminant on its individual images is the remaining arithmetic problem. [Pizzo, Pomerance and Voight, equation (2.6)](https://arxiv.org/pdf/1906.07877#page=3) · Local counts on the images

## Denominators of doubles

For $P\in E$ with rational abscissa $a/b$ in lowest terms, $K=\mathbb Q(\sqrt{bF})$. Away from 2 and 3, ramification means precisely that the valuation of $bF$ is odd. Over each denominator prime of $P$, the total normalized contribution to $N(P)$ is $\log p$ at an unramified prime and $\tfrac12\log p$ at a ramified prime of a quadratic field. Since $\gcd(b,F)=1$, this gives

$$N(P)+\tfrac12\log D_K=\log\operatorname{rad}(b)+\tfrac12\log\operatorname{sf}(|F|)+O(1).$$

Here $\operatorname{sf}$ is the product of primes occurring to odd exponent, and the error from the finitely many bad primes is uniformly bounded. From $\operatorname{rad}(|F|)^2\le |F|\operatorname{sf}(|F|)$ and $|F|\le2H^3$, (2) implies (1) at every point of rational abscissa.

Duplication gives

$$x(2P)=\frac{a(a^3-8b^3)}{4bF}.$$

At every prime $p>3$ of $bF$, the numerator is a unit. At $p\mid F$ this follows from $a^3-8b^3\equiv-9b^3\bmod p$. Thus the reduced denominator of the double has precisely the prime support of $bF$, away from 2 and 3. Every ramified prime of $K$ outside these two divides that denominator. Counting it at half weight in $N(2P)$ and adding half the field discriminant restores the missing half. For genuine quadratic $P$ of rational abscissa, $\bar P=-P$, so the field of $2P$ could shrink only if $4P=O$. In that case the rational double is a 2-torsion point. The equality below also holds whenever the double is rational and finite, since its denominator then counts at full weight:

$$N(2P)+\tfrac12\log D_{\mathbb Q(2P)}=\log\operatorname{rad}(|bF|)+O(1).$$

As $\widehat h(2P)=4\widehat h(P)=2\log H+O(1)$, applying (1) at these doubles proves (2) at the abscissae required in the integer reduction. For $t>0$, $t\ne2$, the factorization above gives $x(P)<-1$. The point is therefore genuinely imaginary quadratic. Its double is also genuinely quadratic. In fact if $x=x(P)<-1$ had double with abscissa $-1$ (the only rational 2-torsion abscissa), then $(x^2+2x-2)^2=0$ by duplication, whose roots $-1\pm\sqrt3$ are irrational. The double cannot be $O$ since $y(P)\ne0$.

## Points whose conjugates have nonzero sum

The rational group on $E$ has rank zero and order six, with torsion points $O,(-1,0),(0,\pm1),(2,\pm3)$. For a genuine quadratic point $R$ with nonzero trace $T=R+\bar R$, the line through $-T=(e,f)$, $R$, and $\bar R$ has rational slope $u=a/b$, $b>0$. It is nonvertical because a vertical pair of conjugates has zero sum. With $z=x(R)-e$ its two intersections besides $-T$ obey

$$z^2+(3e-u^2)z+3e^2-2fu=0.$$

The discriminant is the value of the homogeneous quartic

$$G_T(a,b)=a^4-6ea^2b^2+8fab^3-3e^2b^4$$

divided by $b^4$, so $K=\mathbb Q(\sqrt{G_T(a,b)})$. The degree-two slope map exchanges $R$ and $T-R$. Its four ramification points solve $2R=T$, yielding four distinct branch values, all finite because its two poles are the distinct points $O,T$. Thus $bG_T(a,b)$ has five distinct geometric zeros.

Outside a fixed finite set of primes, integral $u$ gives integral abscissae by the monic quadratic. At $p\mid b$, the quartic is a nonzero square modulo $p$ and $p$ splits for odd $p$. One root has valuation $-2v_p(b)$ by the sum of roots. Since their product is $3e^2-2fu$ and has valuation at least $-v_p(b)$, the other root is integral. This gives $N(R)=\tfrac12\log\operatorname{rad}(b)+O(1)$. Translation by a fixed half of the torsion point $T$ identifies the slope map, up to a fixed fractional linear transformation over a number field, with the abscissa. Both maps are degree two and quotient by the same involution after translation. Canonical height is invariant under translation by torsion. Consequently $h(u)=2\widehat h(R)+O_E(1)$.

Integer abc implies the lower bound $\operatorname{rad}(|bG_T(a,b)|)\gg_\eta H^{3-\eta}$ for a homogeneous form with five distinct roots. Apply this bound, use $|G_T|\ll H^4$, and use $\operatorname{sf}(|G_T|)\le D_K$. It follows that

$$(1-\eta)\widehat h(R)\le N(R)+\tfrac14\log D_K+O_\eta(1).$$

The result applies to all five possible nonzero traces with one constant. Rational points and the finitely many exceptional intersections fit in the additive constant. This proves the forward implication of (1). [Rational group of the fixed curve](https://www.lmfdb.org/EllipticCurve/Q/36/a/4) · [Granville, homogeneous binary-form consequence of abc, Proposition 1](https://dms.umontreal.ca/~andrew/PDF/hyperelliptics.pdf#page=6)

The factors $1/2$ and $1/4$ on the field discriminant are sharp. Explicit sequences of integral quadratic points also force an unbounded additive error when the height multiplier is exactly one, even at those coefficients. The imaginary trace-zero examples are proved on the full curve. Whether the same endpoint obstruction holds on the much smaller family of doubles used in the reverse implication is a separate question. Pell constructions for both coefficients · Second construction at a fixed nonzero trace · Local checks


---

## Integer abc on the reducible slopes, using only two entries

For a primitive positive addition $A+B=C$ write $h=\max(A,B)$ and $R=\operatorname{rad}(BC)$, the product of the distinct primes dividing either $B$ or $C$. Restrict attention to slopes $A/B$ for which the descent cubic has a rational root. Ordinary integer abc is equivalent to the following assertion:

$$
 \text{For every }\eta>0\text{ there is }k_\eta>0
 \text{ such that } R\ge k_\eta h^{2/3-\eta}
 \text{ on every such slope.}
$$

It is even equivalent if the estimate is required only on the part with parameter $x/y\ge2$. The loss $\eta$ matters at the endpoint. Uniform counterexamples at the endpoint

**The parameter and its four factors.** Each reducible positive slope has unique coprime integers $x,y>0$ with $x^3>4y^3$. For $g=\gcd(x^3-4y^3,3x^2y)\mid12$,
$$
 A=(x^3-4y^3)/g,\qquad B=3x^2y/g,\qquad C=(x-y)(x+2y)^2/g .
$$
We have $x^3/24\le h\le3x^3$. Put $R_4=\operatorname{rad}(xy(x-y)(x+2y))$. Away from 2 and 3, the sets of primes of $R$ and $R_4$ are identical. In particular $R/6\le R_4\le6R$. Classification · Height and normalization

**From abc to the four factors.** The auxiliary addition is
$$
 (x-y)(x+2y)^2+4y^3=x^2(x+3y).
$$
The first summand is coprime to $y$, so the common divisor of the three terms divides 4. After dividing it out, the largest entry is at least $x^3/4$, and the radical of the primitive triple is at most $2 R_4(x+3y)\ll Rx$. Applying abc with exponent $1+\epsilon$ gives
$$
 R\gg_\epsilon x^{3/(1+\epsilon)-1}
 \gg_\epsilon h^{2/3-\epsilon/(1+\epsilon)}
$$
for $0<\epsilon<1$. This gives the asserted estimate for every $\eta>0$. Lean verification of the identity, gcd and height

**From the four factors to every addition.** Given any primitive positive $a+b=c$, set $x=c$ and $y=\min(a,b)$. Then $x/y\ge2$, $x-y=\max(a,b)$, $\gcd(x,y)=1$, and $x+2y\le2x$. This gives an admissible reducible slope with
$$
 R\le6R_4\le12x\,\operatorname{rad}(abc),\qquad h\ge x^3/24.
$$
For $0<\eta<1/3$, the asserted estimate gives $\operatorname{rad}(abc)\gg_\eta c^{1-3\eta}$. Taking $\eta=\epsilon/[3(1+\epsilon)]$ gives ordinary abc with the requested $1+\epsilon$. Even a uniform power $R\gg h^\alpha$ with a single $\alpha>1/3$ would imply an absolute positive power lower bound for $\operatorname{rad}(abc)$ on every primitive addition.

The density estimate gives the much stronger $R\ge h^{4/3-\eta}$ on almost all of the reducible slopes. For example, at most $O_\epsilon(H^{1/3+\epsilon})$ slopes of height at most $H$ can have $R<h^{2/3}$. Controlling individual slopes in this smaller set would still have to address the equivalence above.

**Literature context.** The forward implication also follows from Granville’s abc consequence for squarefree binary forms of degree $d$, with exponent $d-2-\epsilon$. Here $d=4$ and the binary form is $xy(x-y)(x+2y)$. The cubic identity gives a direct proof in this case. The inverse substitution above identifies the restricted positive sector of this descent in which the full difficulty persists. [Granville’s theorem, restated as Proposition 6.1](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/heights-and-quantitative-arithmetic-on-stacky-curves/5A484D7A9F8321A733957DE259C112A8)


---

## Integer abc on one family of elliptically indivisible points

**Theorem.** For coprime $u>v>0$ with $v/u\le1/2$, form the addition $a+b=c$ with $a=v^4$, $c=u^4$, and $b=c-a$. In the definition below, retain only the additions whose marked point is indivisible modulo rational torsion. If for every $\epsilon>0$ there is $C_\epsilon$ such that
$$
c\le C_\epsilon\operatorname{rad}(abc)^{1+\epsilon}
$$
on this family, then the same assertion holds on all primitive positive integer additions. The converse follows by restriction.

Ellenberg's earlier construction already permits two fourth-power entries when all the resulting additions are retained. The extra condition in this theorem is the primitivity of the specified point in the free quotient of its rational elliptic-curve group. [Ellenberg, Lemma 4](https://arxiv.org/abs/math/9909098) · Literature comparison

### The marked point and two facts about it

For any primitive positive $a+b=c$, write $4abc=mk^3$ with $m$ positive cube-free and set
$$
 P=(-mk/c,\ m(2a/c-1))\in E_m(\mathbf Q),\qquad E_m:\ Y^2=X^3+m^2 .
$$
Indivisibility means that the image of $P$ in the rational group modulo torsion is indivisible by every prime. Put $t=(1+Y/m)/2$. Over $\mathbf Q(\sqrt[3]m)$ the substitution $x=X/(\sqrt[3]m)^2,\ y=Y/m$ identifies $E_m$ with $E:y^2=x^3+1$, on which $t=(1+y)/2$. For the absolute logarithmic height $h$ and the canonical height on $E$,
$$
 h(t)=3\widehat h+O(1).
$$
The constant is uniform since this is a single curve and a single function. Indeed $3h(x)=2h(y)+O(1)$ and $h(x)=2\widehat h+O(1)$.

1. If $P=[n]G+T$, with $G,T$ rational on $E_m$ and $T$ torsion, then $\log m\le 3\log c/n^2+O(1)$. To see this, write $t(G)=A/D$ in lowest terms with $D>0$. When $G$ is nontorsion, $AD(A-D)\ne0$, and $X(G)^3=4m^2 A(A-D)/D^2$. Thus $4A(A-D)D$ has cube class $m$. In particular $m\le |4A(A-D)D|\le 8\exp(3h(t(G)))$. The quadratic law gives $h(t(G))=\log(c)/n^2+O(1)$. The same height formula bounds $c$ absolutely if $P$ is torsion. Explicit project height bounds
2. At each fixed $n\ge2$ only finitely many fourth-power additions have $P=[n]G+T$ modulo rational torsion. Here is a proof particular to fourth powers. On $E$, the map $\pi=t$ is the quotient by $(x,y)\mapsto(\zeta_3 x,y)$ and has ramification index three at each of its three cusps over $0,1,\infty$. Multiplication by $n$ descends to $L_n:\mathbf P^1\to\mathbf P^1$, of degree $n^2$, with ramification indices one or three because multiplication on $E$ is étale. Translation by a cusp descends to an automorphism permuting the three cusp values, since the translating point is fixed by the order-three automorphism. All these maps are rational over $\mathbf Q$.

   Only finitely many twists have rational torsion outside the three cusps. After untwisting, all such torsion points have degree at most three and bounded height, so Northcott gives finitely many points on $E$. Each with $x\ne0$ comes from at most one positive cube-free $m$, since $x(\sqrt[3]m)^2$ is a nonzero rational number. On each exceptional fixed twist, $w=v/u$ and $\xi=X(P)/w$ satisfy $\xi^3=4m^2 w(w^4-1)$. The smooth projective curve has six fully ramified branch points, genus four, and finitely many rational points by Faltings.

   On all remaining twists, $w^4=\sigma L_n(s)$ with $s=t(G)\in\mathbf Q$ and one of the finitely many cusp permutations $\sigma$. Each of the zero and pole fibers has at least $\lceil n^2/3\rceil$ distinct geometric points. The orders of their zeros and poles are one or three. Hence the degree-four Kummer cover is geometrically connected and totally ramified at $b\ge4$ distinct points. Its normalization has $2g-2=-8+3b\ge4$. Faltings again gives finitely many $w,s$, and a positive reduced slope $w=v/u$ determines its addition. Earlier fixed-index argument for two squares · [Faltings, original finiteness theorem](https://doi.org/10.1007/BF01388432)

### A uniform consequence of the restricted hypothesis

For each retained *shape* before the indivisibility test, let $r=\operatorname{rad}(uv(u^4-v^4))$ and $F=4uv(u^4-v^4)$. Its twist is $m=K_3(F)$, where $K_3$ reduces prime exponents modulo three. Fix $\delta,\gamma>0$. Under the restricted hypothesis, for all sufficiently large $u$ with $v/u\le1/2$,
$$
 r\le u^{4-\delta}\quad\Longrightarrow\quad m\le u^\gamma. \tag{1}
$$
Indeed, large additions meeting the displayed deficit must be divisible by the restricted inequality with fixed slack. In any infinite sequence of such additions their least dividing primes tend to infinity by fact 2. Fact 1 then gives $\log m=o(\log u)$. This proves (1) with a single cutoff for each fixed $\delta,\gamma$.

### Squaring, followed by translation

If full abc fails, take arbitrarily large primitive sources $v+(u-v)=u$ with $v\le u/2$ and $\operatorname{rad}(uv(u-v))\le u^{1-\eta}$ for fixed $\eta>0$. Their fourth-power radicals satisfy $r\le4u^{4-\eta}$. For any positive integer $F$, $\operatorname{rad}(F)^3\le F K_3(F)^2$ by comparing prime exponents. Since $F\le4u^6$, ordinary squaring $(u,v)\mapsto(u^2,v^2)$ gives
$$
 r_{\mathrm{next}}\le r(u^4+v^4)\le 2\cdot4^{1/3}u^6m^{2/3}.
$$
Whenever $m\le u$, this is at most $(u^2)^{7/2}$ at large $u$. Choose one initial pair beyond the cutoffs in (1) for $(\delta,\gamma)=(\eta/2,1),(1/2,1)$ and the absolute squaring cutoff. The entire sequence $(u^{2^j},v^{2^j})$, $j\ge1$, now has $r\le (u^{2^j})^{7/2}$. Its logarithmic separation $\beta=\log v/\log u<1$ is fixed.

Set $\theta=1-\beta$ and choose $\delta=\gamma=\theta/8$. Write a pair at a late squaring level as $(U,V)$ so $V\le U^\beta$. For $B=VU(U+V)$ the odd primes dividing $B$ do not divide $(U-V)(U^2+V^2)$. Thus $K_3(B)\le4m$, allowing all possible overlap at two. Translating $(U,V)\mapsto(U+V,V)$ gives
$$
 r_{\mathrm{next}}\le \operatorname{rad}(B)(U+2V)((U+V)^2+V^2)
 \ll U^{3+(2+\beta)/3}m^{2/3}.
$$
If $m\le U^\gamma$, the exponent on the right is $4-\theta/4$. For sufficiently large $U$ its constant is absorbed to give $r_{\mathrm{next}}\le (U+V)^{4-\delta}$.

Start at a squaring level above these new fixed cutoffs, including those for $(1/2,\gamma)$ and $(\delta,\gamma)$ in (1). From this point, keep $V$ fixed. The previous bounds and (1) imply $m\le U^\gamma$ at every term $U=U_0+jV$ of the progression. Coprimality, $V/U\le1/2$, and $V\le U^\beta$ persist. For each sufficiently large prime $q>2V$, choose $1\le b\le V$ with $qb\equiv U_0\bmod V$. Then $U=qb$ occurs in the progression, $v_q(U)=1$, and $q\nmid V(U^4-V^4)$. Its twist satisfies $m\ge q\ge U/V$, contradicting the preceding bound as $q\to\infty$ with $V$ fixed. This proves the theorem.

The cutoff for the translation is chosen after fixing the base of the squaring sequence. The proof uses no effective bound for that cutoff. The interval $v/u\le1/2$ holds at every use of the restricted hypothesis. Independent cutoff audit · Lean scope and replay


---

## Integer abc can be tested using primes of exact multiplicity one in a single sum

For a positive integer $n$, put $J(n)=\prod_{v_p(n)=1}p$, with the empty product equal to one. Write $R=\operatorname{rad}(XY(X^4-Y^4))$ for coprime integers $X>Y>0$.

**Theorem.** Fix any $0<\sigma<1/6$ and any $0<\rho<1$. Integer abc is equivalent to the following assertion. For every $\epsilon>0$ there is $C_\epsilon$ such that
$$
       X^4\le C_\epsilon R^{1+\epsilon}
$$
for every pair satisfying $Y/X\le\rho$ and $J(X+Y)\ge X^\sigma$. The constant may depend on the prescribed $\sigma,\rho$. For example, take $\rho=1/2$ and $\sigma=1/8$. The equivalence still holds if the test is further limited to the additions whose marked elliptic point is indivisible modulo rational torsion. The version without the elliptic condition has an entirely elementary proof.

It suffices in fact to use a fixed cubic polynomial. For coprime $s>2V>0$, set
$$
 A=s(s^2-3V^2),\quad B=2V^3,\quad g=\gcd(A,B),\quad X=A/g,\quad Y=B/g .
$$
For any fixed $0<\theta<1/2$, abc on just this family with $J(s+2V)\ge s^\theta$ and $Y/X\le\rho$ implies integer abc. The converse follows by restriction. These integer formulas give the map $T_3(s/(2V))$, where $T_3(z)=4z^3-3z$ is the third Chebyshev polynomial.

### Why the simple primes survive

Coprimality gives $g\mid2$. The lines that enter the calculation come from
$$
 A-B=(s-2V)(s+V)^2,\qquad A+B=(s+2V)(s-V)^2 .
$$
For $p>3$ occurring once in $s+2V$, both $V$ and $s-V$ are units at $p$. Thus $p$ occurs exactly once in $X+Y$, and also in $X^4-Y^4$. In particular $J(s+2V)\le6J(X+Y)$. In the sector $s\ge4V$ we have $X\asymp s^3$ with absolute constants. Given $\sigma<1/6$, fix $3\sigma<\theta<1/2$. For all sufficiently large $s$, the explicit test $J(s+2V)\ge s^\theta$ then implies $J(X+Y)\ge X^\sigma$. It remains to prove the sufficiency of the explicit test.

### Four initial additions from one hypothetical abc violation

Assume the asserted restricted inequality. For any fixed $\delta>0$ with $\delta<12$, a sufficiently large pair in the sector $s\ge4V$, $Y/X\le\rho$ with $R\le s^{12-\delta}$ must have $J(s+2V)<s^\theta$. Indeed $X^4\asymp s^{12}$, so choose fixed $\epsilon>0$ with $(12-\delta)(1+\epsilon)<12$.

The same implication holds when the hypothesis tests only elliptically indivisible points. A prime $p>3$ occurring once in $s+2V$ occurs once in the cube-free twist parameter $m=K_3(4XY(X^4-Y^4))$. Consequently $J(s+2V)\le6m$. At increasing heights of elliptically divisible fourth-power additions their least prime dividing index $\ell$ tends to infinity by fixed-index finiteness. The uniform division height bound gives $\log m\le 3\log(X^4)/\ell^2+O(1)$. Thus every sufficiently large divisible addition on this sector has $6m<s^\theta$. These two geometric facts are needed only for the optional elliptic restriction. Full statements and proofs

If full abc fails, primitive sums $v+(u-v)=u$ with $v\le u/2$ have $\operatorname{rad}(uv(u-v))\le u^{1-\eta}$ at arbitrarily large heights for some fixed $\eta>0$. Choose a fixed integer $N\ge16$ large enough that $2\theta+1/N<1$ and that $s/V\ge2^N-2$ ensures $Y/X\le\rho$. Put $T=u^N,\ V=v^N$. The geometric sum for $(u^N-v^N)/(u-v)$ gives
$$
 \operatorname{rad}(TV(T-V))\le N T^{1-\eta/N},\qquad \operatorname{rad}(V)\le T^{1/N}.
$$
The radical of each output is supported on the factors of
$$
 2V\prod_{i=-2}^{2}(s+iV)(s^2-3V^2)(A^2+B^2).
$$
For the four consecutive values $s=T+jV$ with $j=-2,-1,0,1$, two displayed linear factors are $T$ and $T-V$. The other three linear factors cost $O(T^3)$ and the quadratic and sextic together cost $O(T^8)$. Hence each starting radical is $O_N(T^{12-\eta/N})$. Taking $u$ sufficiently large proves $J(t)<t^\theta$ at each of $t=T,T+V,T+2V,T+3V$.

### One more step costs strictly less than the output height

Keep $V$ fixed. If the preceding four lines $t=s-2V,s-V,s,s+V$ have $J(t)<t^\theta$, then each has $\operatorname{rad}(t)\le\sqrt{tJ(t)}\le t^{(1+\theta)/2}$. The one new line and the quadratic and sextic together cost $O(s^9)$. The factor $\operatorname{rad}(V)$ costs at most $s^{1/N}$. This gives
$$
 R\ll s^{11+2\theta+1/N}.
$$
The exponent is strictly below 12. The two thresholds, for the four initial cases and for this fixed exponent gap, can both be fixed before choosing $u$. Applying the restricted inequality gives $J(s+2V)<(s+2V)^\theta$. Induction from $s=T+2V$ would therefore give $J(t)<t^\theta$ throughout $t=T+kV,\ k\ge0$. For any sufficiently large prime $q>V$, select $1\le b\le V$ with $qb\equiv T\bmod V$. Then $t=qb$ occurs in this progression and $q$ occurs exactly once. Since $V$ is fixed, $J(t)\ge q\ge t/V>t^\theta$ for arbitrarily large $q$. This contradiction proves the theorem.

Ellenberg's radical transfer already reduces abc to additions with two fixed powers. The new condition proved here is the polynomial lower threshold on primes occurring exactly once in one specified sum of roots. We make no claim of historical priority. The argument supplies no upper bound for $X^4$ on the selected pairs. [Ellenberg, Lemma 4](https://arxiv.org/html/math/9909098v1) · Independent arithmetic audit · Lean scope and receipt


---

## Perfect-power steps and three squareclasses

Fix any integer D≥1 and any real κ>0. Full abc is equivalent to the following single restriction of the four-term test. For each ε>0 require

    rad(V t(t−V)(t−2V)(t−3V)) ≫_{D,κ,ε} t^(3−ε)

only for coprime t≥8V>0 such that V is a perfect Dth power, rad(V)≤t^κ, and J(t)≥t^(1/4), where J retains precisely the primes of valuation one. The step can have unboundedly many prime factors. The cutoff and implicit constant need not be uniform in D or κ.

Necessity follows from the square-pencil radical comparison. For sufficiency, start from a putative fixed-deficit sequence v+(u−v)=u, v≤u/2, rad(uv(u−v))≤u^(1−η). Choose N divisible by D, with 1/N≤κ, 1/N<1/8, and 2ᴺ≥8. Put T=uᴺ and V=vᴺ. The starting three endpoints t=T,T+V,T+2V have the two lines T and T−V in their four-term blocks. The geometric quotient gives rad(VT(T−V))≤N T^(1−η/N), so each block radical is O_N(T^(3−η/N)). Throughout the progression t=T+kV, coprimality is unchanged, V=(v^(N/D))ᴰ, rad(V)≤T^(1/N)≤t^κ and t≥8V. Thus the restricted hypothesis forces J(t)<t^(1/4) at all three starting endpoints, for sufficiently high T. Three consecutive small endpoints have radicals at most t^(5/8) each; the fresh endpoint costs at most t. Hence the next block radical is ≤t^(1+15/8+1/N), strictly below exponent three. Fixing both cutoffs before choosing the original source lets this implication propagate along the entire row, contradicting an arbitrarily large prime of exact multiplicity one at an endpoint. This proves the equivalence on the *intersection* of the restrictions.

## Three square-like entries on a power-step row

Let sf denote the squarefree kernel (prime exponents reduced modulo two). Fix D≥3 and a finite set S of primes. Only finitely many primitive pairs t≥8wᴰ>0 have **three** of t,t−wᴰ,t−2wᴰ,t−3wᴰ with squarefree kernels supported on S. This holds without any endpoint filter. Consequently along any unbounded such sequence at least two of the four kernels escape every fixed bound, in the precise sense that the second-largest squarefree kernel tends to infinity. With J(t)≥t^(1/4) the untagged triple alone must also contain an unbounded squarefree kernel (its maximum tends to infinity). This establishes a pointwise obstruction to three fixed squareclasses. It does not impose a numerical rate of escape or treat arbitrary squarefull numbers, whose prime exponents can be odd.

To prove this fix i<j<k among 0,1,2,3 and fix the three squareclasses a,b,c; there are finitely many choices. Write the three entries as ax²,by²,cz². Their roots are pairwise coprime: a common p would give p² dividing an index difference times wᴰ, but p cannot divide w and the nonzero difference is ≤3. The triple of roots lies on the smooth diagonal conic

    (k−j)ax² − (k−i)by² + (j−i)cz² = 0.

If it has rational points, choose a rational parametrization by three homogeneous integral quadratics Q₁,Q₂,Q₃ without common geometric zero. The choice depends only on the fixed conic. At a coprime parameter pair X,Y the gcd g of their three values divides a fixed integer: homogeneous Bézout identities put fixed multiples of powers of X and Y in the ideal of the three forms. Since x,y,z are primitive, their projective equality gives (x,y,z)=±(Q₁,Q₂,Q₃)/g. In particular

    a Q₁(X,Y)² − b Q₂(X,Y)² = (j−i) g² wᴰ.

The quartic on the left has four distinct geometric zeros. On the conic they are ax²=by²=cz²; all three coordinates are nonzero and the independent signs give four distinct projective points. A degree-four divisor with four distinct points is reduced.

For clarity, over a fixed splitting field write the four linear factors as L₁,…,L₄. Enlarge a fixed finite set of places to include all coefficients, scalar contents, determinants of distinct factors, and prime divisors of (j−i)g. At every remaining place at most one Lᵢ(X,Y) has positive valuation by primitive coordinates, so that valuation is a multiple of D. The homogeneous ratio (L₁L₂)/(L₃L₄) lies in finitely many Dth-power classes by finite generation of S-units and finiteness of the ideal class group. For each class, adjoining a Dth root of the ratio times the inverse class representative gives a geometrically connected cyclic cover over the algebraic closure, totally ramified at all four simple zeros or poles. Its genus is D−1 by Riemann–Hurwitz. Faltings gives finitely many parameters for D≥3. Every parameter determines the primitive root triple, hence t and the positive step, uniquely. This is the binary-form mechanism of Darmon and Granville; the ratio is used so that projective scaling causes no ambiguity even for D not dividing four. [Darmon–Granville, *On the equations zᵐ=F(x,y) and Axᵖ+Byᑫ=Czʳ*](https://doi.org/10.1112/blms/27.6.513)

With just two bounded kernels of exponents e,f the difference already gives the generalized Fermat equation axᵉ−byᶠ=(j−i)wᴰ. For e,f≥2 the same coprimality proof applies, so Darmon–Granville gives finiteness when 1/e+1/f+1/D<1. In particular any specified *pair* of cube-free kernels cannot both remain bounded for D≥4. The two-square signature (2,2,D) never satisfies that inequality, explaining why the conic and the third squareclass are needed for the square result above. [Primary theorem](https://www.math.mcgill.ca/darmon/pub/Articles/Research/12.Granville/pub12.pdf)

For fixed D,κ and any preassigned bound on the three squarefree kernels, the equivalent test can omit all such configurations: start the proof with N divisible by lcm(D,3), so the steps are cubes as well as Dth powers and the exceptional triples form a finite set. This last assertion concerns fixed bounds independently of height.


---

## A paired-power criterion and two counterexamples to a census prediction

Let $u\ge2v>0$ be coprime integers, $t=u^8+v^8$, and $J(t)=\prod_{p\parallel t}p$. Ordinary integer abc is equivalent to the following single case distinction. For every $\epsilon>0$ there is $c_\epsilon>0$ such that all these pairs satisfy
$$
\begin{cases}
\operatorname{rad}(uv(u^8-v^8))\ge c_\epsilon t^{1-\epsilon},& J(t)^4\ge t,\\
\operatorname{rad}(uv(u^8+v^8))\ge c_\epsilon t^{3/4-\epsilon},& J(t)^4<t .
\end{cases}
$$
Under abc the additions $v^8+(u^8-v^8)=u^8$ and $u^8+v^8=t$ give exponent $1-\epsilon$ in both branches. Conversely test a primitive addition $v+(u-v)=u$, taking its smaller summand $v$, and put $R_0=\operatorname{rad}(uv(u-v))$. On a tagged pair, $(u^8-v^8)/(u-v)\le8u^7$, so $R_0\ge c_\epsilon t^{1-\epsilon}/(8u^7)\gg_\epsilon u^{1-8\epsilon}$. On an untagged pair $\operatorname{rad}(t)^2\le t J(t)<t^{5/4}$, hence $R_0\ge\operatorname{rad}(uv)\gg_\epsilon t^{1/8-\epsilon}\gg_\epsilon u^{1-8\epsilon}$ for small $\epsilon$. Taking $\epsilon$ arbitrarily small recovers abc. This uses only the *first* prospective endpoint; the alternative tests need no later translate. The unconditional reduction to the minus branch on **all** pairs already follows by the same quotient bound, as in the earlier fourth-power transfer. This is an equivalence, not a proof of either estimate.

**Audit of the 12:51 checkpoint.** If the first endpoint $u^N+v^N$ is untagged, then $\operatorname{rad}(uvt)<t^{5/8+2/N}$. Its quality is strictly greater than $8N/(5N+16)$. If $t_j=u^N+jv^N$ are untagged for $j=1,2,3$, then $t_1t_3+v^{2N}=t_2^2$ is primitive, and its radical is less than $(t_1t_2t_3)^{5/8}v<t_2^{15/8+1/N}$. This gives the stated $16N/(15N+8)$. Both estimates are lower bounds on quality. For $R_0\le u^{1-\eta}$, $E(u-v)=(u-v)\operatorname{rad}(uv)/R_0\ge\frac12u^\eta\operatorname{rad}(uv)$. Divisibility gives $E(u^N-v^N)\ge E(u-v)$. This lower bound does not imply that other primes have zero excess, either on that line or elsewhere. In particular failure of a numerical concentration prediction cannot refute this lower bound.

For an odd prime $p\nmid uvc$, $g=u/v$, and $p\mid u^n+cv^n$, the exact identity is
$$v_p(u^n+cv^n)=v_p(\log_p g)+v_p(n-\rho_p),\qquad
\rho_p=\log_p(-c)/\log_p(g).$$
Indeed $g^n/(-c)$ lies in $1+p\mathbf Z_p$, where the logarithm preserves valuation. For non-Wieferich $p$, the first summand equals **one**; the valuation *minus one* then equals $v_p(n-\rho_p)$. Wieferich primes can contribute additional first-occurrence excess and cannot be dropped. When $c=\pm1$, $\rho_p=0$ and the *non-Wieferich* lifting multipliers divide $n$; this bound need not cover the Wieferich factors. A common rational target occurs precisely when $g$ and $|c|$ are multiplicatively dependent (including $|c|=1$): a rational equality of logs gives a rational root of unity upon clearing denominators, since the kernel on rational $p$-units is $\{\pm1\}$. Conversely dependence gives the same rational log ratio at every good place. The condition $p\mid u^n+cv^n$ must still be checked.

**Correction to the 12:52 checkpoint.** The third registered prediction requires the residual normalized excess from primes $p>100$ with $p\nmid 2N(u-v)$ to be below $0.02$ in every case. It fails on each of the primitive inputs
$$1024+2187=3211,\quad N=9,\quad p=127;\qquad 161+6400=6561,\quad N=11,\quad p=199.$$
In each case $p$ occurs to exponent **exactly two** on the minus line $u^N-v^N$ and divides neither $2N$ nor $u-v$. The individual contributions are respectively $0.06666092$ and $0.05475197$. The verifier proves the strict threshold comparison via the integer inequality $p^{50}>u^N+v^N$ and verifies both input radicals. These witnesses concern D3; both are on the minus line, which is outside the D2 statistic. No inference about primes elsewhere in the 484 cases follows from these two factorizations alone. The 12:51 and 12:52 labels refer to the ordinary dated mathematical checkpoints; no session transcript is required for replay.

Run `python3 check.py | diff - counts.txt`.
