# Two reciprocity conditions on the trace words

Let $U=13\cdot29^b$, $b=227+256j$. On the four-digit half-word of Note 63 or the six-digit half-word of Note 65, the following two conditions leave **73 of 754 locally smooth base branches**. The first is Gaussian quartic reciprocity and the second is rational quadratic reciprocity. The count assumes exact equality of the trace with $2U$. It has no denominator-primality hypothesis.

## The Gaussian half-word

Let $H=((x,y),(z,w))$ be a digit matrix with determinant $\delta=\pm1$, $P=x^2+y^2$, $D=xz+yw$, and $U=tP+D$. One has

$$
 U-\delta i=(x+iy)((tx+z)-i(ty+w)).
$$

In particular $P\mid U^2+1$, so $P$ is coprime to $13\cdot29$. For these benchmark words $P$ is odd, either directly from the even half-digits in the four-digit representation, or from the Pell identity $P^2\mid U^2+1$ and $U^2+1\equiv2\pmod4$ for a general half-word. Write $\pi$ for a primary associate of $x+iy$. For coprime primary Gaussian integers the fourth-power reciprocity sign is $(-1)^{(N\alpha-1)(N\beta-1)/16}$. It equals one when $\beta=U$ since $U\equiv1\bmod8$. The quartic symbol of $i$ modulo $\pi$ equals $i^{(P-1)/4}$. To see this, factor $(\pi)$, apply Euler's criterion at each odd Gaussian prime and note that $n\mapsto(n-1)/4\bmod4$ is additive on products of norms $n\equiv1\bmod4$. This handles prime powers and composite $P$. The normalization unit has quartic symbol one modulo the rational integer $U$ by the same norm formula. Consequently

$$
 \left[\frac{x+iy}{13}\right]_4
 \left[\frac{x+iy}{29}\right]_4^b
 = i^{\delta(P-1)/4}. \tag{1}
$$

See the definition of the Gaussian quartic Jacobi symbol and the reciprocity formula in [BRICS RS-03-8, p. 12](https://www.brics.dk/RS/03/8/BRICS-RS-03-8.pdf#page=12).

At $q=13,29$ fix $h=5,12$, respectively, with $h^2=-1\bmod q$. The exponent $\psi_q(x,y)$ of the local quartic symbol is characterized by

$$
 h^{\psi_q(x,y)}
 =\left(\frac{x+hy}{x-hy}\right)^{(q-1)/4}\pmod q .
$$

The two prime ideals above $q$ send $i$ to $h$ and $-h=h^{-1}$, which gives the ratio. Both coordinates in the ratio are units because their product is $P$. Thus the quartic-symbol calculation is defined on every direction counted here. On the full projective line, the fractional linear transformation is a bijection from the $q-1$ nonisotropic directions to $\mathbf F_q^\times$. Each fourth-root exponent occurs $(q-1)/4$ times. Thus the general half-word law (1) leaves 84 of 336 ambient pairs of directions for each specified $\delta,P\bmod16$. It also describes an oriented Gaussian prime of norm $p$ dividing $U-i$, even without a square-divisibility assumption.

## The four-digit coordinates and their signs

Use the signed parameters $A>0, R\in2\mathbf Z, A\in2\mathbf Z$, $F=1+AR$, $2t=AF^4+R$, $K=P-AD$, $Q=(A^2F^4+F+1)/2$. The four-digit product is the one in Note 63, so $\delta=1$. On its positive branch these are the period-nine words. On the other branch set $A=a>0,\ R=-v<0$. Note 65 identifies this matrix exactly with its positive six-digit product and proves that the benchmark size condition forces this same $2t$. Hence (1) applies to both genuine words. The oddness of $F$ and $|A|\ge2$ give $A^2F^4+F+1>0$, so $Q$ is positive on both branches. The trace equality ensures $U>0$.

On the positive four-digit word the center is likewise forced if the parameters initially have arbitrary positive parity and $t$ is left free. Matrix multiplication modulo two gives $(x,y)=(1,A)\bmod2$. The Pell identity with odd $U$ forces $P$ odd, hence $A$ even. Write $S=AF^4+R,\ C=z^2+w^2$. The Gram equations $PC=D^2+1,\ SD+C=PF^4$ give $\gcd(D,P)=1$ and $P\mid2t-S$, since $P\mid2tD+C$ by the Pell identity. The half-digits give $P\ge A^8F^{12}$, which implies $0<S<P,\ P^2>26^3$ for $A\ge2,\ R\ge1$. The benchmark size condition $U^3\le13^3P^4$ implies $t^3\le13^3P$, hence $0\le2t<P$. Therefore $2t=S$ and $R$ is even.

Multiplying four matrices gives $x\equiv1,\ y\equiv0\bmod4$. The even rows with $2U\equiv2\bmod16$ satisfy $A+9R\equiv2\bmod16$, $P\equiv1+4A\bmod16$ and $Q\equiv1+A\bmod8$, as a finite check on the even residues modulo 16 shows. The polynomial identities give $K+AU=PQ$ and $F^2AU\equiv-1\bmod Q$.

Write $A=2^h a$ with $a$ positive odd. Since $Q=1+(A/2)(AF^4+R)$, one has $Q\equiv1\bmod a$. Quadratic reciprocity gives $(-A/Q)=1$ in each of four cases. For $A\bmod8=0,4$, $Q\equiv1,5\bmod8$, respectively, and the latter case has $h=2$. For $A\bmod8=2,6$, we have $h=1$ and $(a\bmod4,Q\bmod8)=(1,3),(3,7)$. The supplementary signs cancel in each case. The congruence $F^2(-A)U\equiv1\bmod Q$ then yields $(U/Q)=1$. Also $(U/P)=(-1)^{(P-1)/4}=1$. Here $U$ is a square root of $-1$ at every odd prime dividing $P$, so Euler's criterion gives the formula including multiplicities. Finally $U\equiv1\bmod4$, so rational reciprocity and $K\equiv PQ\bmod U$ give

$$
 (K/U)=(P/U)(Q/U)=1. \tag{2}
$$

This argument uses the signed numerator $K$ in (2), and therefore works on the six-digit words with $K<0$. On an integral row, $P,Q,K$ are units at each of 13 and 29. This follows for $P$ from $P\mid U^2+1$, for $Q$ from $F^2AU\equiv-1\bmod Q$, and for $K$ from $K\equiv PQ\bmod U$.

## The finite test

For $q=13,29$, each trace-zero pair has a unique parameter $s=A/K\bmod q$. Put $L=1+6s^2+s^4,\ B=1+10s^2+5s^4$. Both are units at every $s$ in these two finite fields. By the chart of Note 63,

$$
 K=B^3/L^4,\quad P=B^4/L^5,\quad
 (x,y)=(B^2/L^3)(1+s^2,2s),\quad F=(1-s^2)L^2/B^2 .
$$

In particular $\psi_q=\psi_q(1+s^2,2s)$. The parameters $s=0,\pm1$ give valid entries, including $s=0$ where $A=R=0\bmod q$. Equations (1) and (2) become

$$
 \psi_{13}-\psi_{29}=A\bmod4,\qquad
 (B(s_{13})/13)=(B(s_{29})/29).
$$

The independent Python verifier scans all $q^2$ digit pairs, takes the fourth-power character of the actual first row, checks the chart and its inverse, and checks smoothness by finite differences. It finds 157 branches satisfying the first condition, 362 satisfying the second and 73 satisfying both. Among the latter 37 have $A=0\bmod4$, and 36 have $A=2\bmod4$.

On the $29$-axis exactly three choices remain.

$$
 29\mid AR\Longrightarrow
 (A\bmod4,A\bmod13,R\bmod13)\in
 \{(0,0,0),(2,2,7),(2,11,6)\}.
$$

Here $29\mid A$ is equivalent to $29\mid R$ on the trace fiber. At 13, $R=0$ also at $s=6,7$, where $A\ne0$. Replacing $R$ by $-v$ gives the sign convention for Note 65. The three advertised implications $377\mid A\Rightarrow4\mid A$, $13\mid F\Rightarrow29\nmid AR$ and $29\mid F\Rightarrow13\nmid A$ follow. If $377\mid F$, the signs of $A=\pm1$ in the two finite fields agree when $4\mid A$ and are opposite otherwise.

At modulus $2^h13^k29^\ell$, $h\ge2,\ k,\ell\ge1$, each base branch has $2^{h-2}13^{k-1}29^{\ell-1}$ lifts with the prescribed trace. At 2, once even $A$ is chosen the derivative in $R$ is odd, yielding the unique $R$. Each odd-prime point is smooth, giving $q$ lifts per trace lift. The two characters factor through the base, so the exact count after these two tests is 73 times that factor. Every such local pair also has infinitely many positive integral representatives yielding a genuine period-nine word with the prescribed trace congruence, by the construction of Note 61. This is a necessity for an exact sparse trace and establishes no density of exact global rows. For example $(A,R)=(754,6032)$ is a positive genuine word with $T=2\bmod16$, $T=0\bmod377$, and branch $(A\bmod4,s_{13},s_{29})=(2,0,0)$, which the exact-trace law excludes.

These are necessary conditions for an exact trace on both word families. The count concerns residue classes. The elementary chart and the two reciprocity laws supply the link from an integral row to the finite test. [Independent matrix-based branch count and signed controls](../scripts/benchmark_trace_reciprocity.py) · [Period-nine word](63-the-period-nine-trace.md) · [Signed realization of the six-digit word](65-the-positive-period-thirteen-word.md)

## An effective bound on the common power of 29 in the two parameters

Let $T=26\cdot29^b$ for $b=227+256j$ in the positive four-digit family of Note 63 or the signed realization of the positive six-digit family in Note 65. Then

$$
 e=v_{29}(A)=v_{29}(R),\qquad 3375e\le16b+1048 .
$$

In particular $e\le3$ at the open index $b=739$. Both conclusions hold for every exact row in the two families, independently of primality of the denominator. The bound is effective. Applying Note 66 to the divisor $A=0$ gives a stronger asymptotic bound with ineffective constants.

### The certificate

Write $a=A>0,\ v=|R|>0,\ W=a^{25}v^{16}$. For $e>0$ we have $a\ge29,\ v\ge2$. The height windows in Notes 63–64 give $W\le2T=52\cdot29^b$. On the opposite-sign branch this follows from $T>W(1-16/(av))>W/2$.

Use the polynomials $B(T,s),L(T,s),J(T,s)$ of Note 63, where $s=A/K$, $K=P-AD$. The matrix identities also hold for signed $R$. Since $K\equiv1\bmod A$, $v_{29}(s)=e$. On both charts

$$
 (A,R)=\left(sB(T,s)^3/L(T,s)^4,\ J(T,s)L(T,s)^4/B(T,s)^5\right).
$$

The denominators are units at $s=0$. Substituting $T=0$ changes each coordinate by a multiple of $29^b$ in $\mathbf Z_{29}$. Put $L=1+6s^2+s^4,\ B=1+10s^2+5s^4$ and $J=((1-s^2)L^2-B^2)/s$. The coordinates $a_0=sB^3/L^4,\ r_0=JL^4/B^5$ are integral power series for $s\in29\mathbf Z_{29}$, with first terms $s$ and $-9s$.

The coefficient file specifies an integral polynomial $C(A,R)$ of bidegree $(16,10)$. Its second line gives 93 coefficients indexed by odd $i+j$ in lexicographic $(i,j)$ order, $0\le i\le16,\ 0\le j\le10$. The first line records the bidegree, the first nonzero Taylor degree 135 and the coefficient 1-norm

$$
 H=1644983075350615675852999124820502902808953962559517505294016.
$$

The linear part is $c(9A+R)$ with $c$ odd. The exact series $C(a_0,r_0)$ vanishes through degree 134 and has degree-135 coefficient $5\bmod29$. These identities and

$$
 H^{25}52^{16}<29^{1049}
$$

are direct integer computations. Consequently the actual value $C(A,R)$ is divisible by $29^{\min(135e,b)}$. If $b>135e$, its exact valuation is $135e$.

### Transfer to a nonzero integer

The even digit matrices give $T\equiv9A+R\bmod4$. Since all other monomials of $C$ have degree at least three, this gives $C(A,R)\equiv cT\equiv2\bmod4$, so its value is nonzero on either branch. Every monomial satisfies $a^iv^j\le W^{16/25}$, since $i\le16,\ j\le10<16^2/25$. Therefore

$$
 0<|C(A,R)|^{25}\le H^{25}52^{16}29^{16b}
                 <29^{16b+1049}<29^{25b}.
$$

The last inequality uses $b\ge227$. Thus $29^b$ cannot divide the nonzero integer $C(A,R)$. This forces $b>135e$, and hence $29^{3375e}\le |C(A,R)|^{25}<29^{16b+1049}$. Taking integer exponents proves the bound. The expansion $r_0=-9s+O(s^3)$ then gives $v_{29}(R)=e$. For $e=0$, the direct finite-field scan of the trace-zero fiber at 29 shows $A=0\bmod29$ if and only if $R=0\bmod29$.

[Kernel-checked leading-order transfer and exponent comparisons](../lean/TraceAxisCertificate.lean) · [Exact Taylor and height verifier](../scripts/benchmark_trace_axis.py) · [Integer coefficients](../scripts/data/period_nine_axis_16_10.txt) · [All-length fixed-prime estimates](67-alternating-power-pell-words.md#fixed-primes-in-the-first-digit-and-the-common-base)

## The power of 29 in the common base at 739

Let $T_*=26\cdot29^{739}$. For every signed integer solution $|T(A,R)|=T_*$ of the period-nine trace equation, **$29^2\nmid F$**, where $F=1+AR$. This includes the positive period-nine family and Note 65's six-digit realization from $(A,R)=(a,-v)$, where $F=-(av-1)$. The cofactor and the prime factors of the Pell denominator are unrestricted. If $29\mid F$, then $v_{29}(R^2-1)=v_{29}(P-2)=4$ and $v_{29}(A^2-1)=1$.

The 58,848-byte compressed certificate contains two polynomials, with the size ranges meeting at $|A|=29^{15}$. Each polynomial has 394 terms and uses 370 samples modulo $29^{739}$. Their total degrees are 37 and 31. The bit lengths of the signed absolute bounds are respectively 219 and 630 below the bit length of the modulus.

### Both signs give the same local parameter

Write $K=P-AD$ and $x=A/K$. The Pell identity gives $29\nmid P$. If $29\mid K$, the quintic Appell identity $\widehat B_5(K,A,T)=P^4$ forces $29\mid P$, since $B_5(0,0)=0$. Thus $x$ is defined modulo each power of 29. At a modulus $29^v$ with $v\le739$, the quartic and quintic chart reduces to

$$
 L=1+6x^2+x^4,\quad B=1+10x^2+5x^4,\quad J=-x(x^2+3)(x^6+33x^4+27x^2+3),
$$

$$
 A=xB^3/L^4,\qquad R=JL^4/B^5,\qquad F=(1-x^2)L^2/B^2.
$$

Here $L=P^3/K^4$ and $B=P^4/K^5$ in the local ring, so both denominators are units. If $g=29^e$ divides $F$ and $e\le v$, then $x\equiv\sigma\pmod g$ for a unique $\sigma\in\{1,-1\}$. Both $A(x)$ and $R(x)$ are odd functions on the trace-zero chart. Consequently $(\sigma A,\sigma R)$ is the chart value at $1+gz$ for some $z$ modulo $29^v$. Its center is $(1,-1)$. Put $X=\sigma A-1$, $Y=\sigma R+1$. Both are odd integers for either sign of $\sigma$. Indeed the verifier multiplies the four digit matrices at all 16 pairs modulo 4. The trace is $2\bmod4$ only at $(0,2)$ and $(2,0)$.

### Exact support and height tests

Each certificate polynomial $C(X,Y)$ has odd coefficient sum, so $C(X,Y)$ is odd. The verifier evaluates it on the displayed chart at $x=1+gz$ for $z=0,\ldots,\lceil v/e\rceil-1$. All evaluations vanish modulo $29^v$. To pass to arbitrary $z$, multiply by common powers of the unit denominators $L,B$. The product is an integer polynomial in $1+gz$. Its coefficient of $z^j$ is divisible by $g^j$, so modulo $29^v$ it has degree less than $\lceil v/e\rceil$. Newton's forward-difference formula extends the sample vanishing to every $z$. This is precisely Note 64's `PellTraceInterpolation.nilpotent_samples` argument, with the nilpotent increment $g$ in $\mathbf Z/29^v$. This proves $29^v\mid C(X,Y)$ on the whole disk for both signs.

For the signed range put $a=|A|$, $r=|R|$. At $x=\sigma$ the first chart coordinate is $\sigma$, so $A\equiv\sigma\pmod g$. The shifted divisibility $F^4\mid R(T-R)+1$ gives $R^2\equiv1\pmod{g^4}$ since $4e\le739$. Parity rules out absolute value one in either coordinate. Axial solutions have $F=1$. Hence $a\ge g-1$ and $r\ge g^4-1$. Same-sign pairs satisfy $a^{25}r^{16} < T_*$. On the opposite-sign branch Note 64 gives $T_* > a^{25}r^{16}(1-16/(ar))$. On this box $ar>32$. Therefore for either sign

$$
 g-1\le a\le \left\lfloor\bigl((2T_*-1)/(g^4-1)^{16}\bigr)^{1/25}\right\rfloor,
 \qquad a^{25}r^{16}\le 2T_*-1.
$$

On an interval $l\le a\le u$, set $t=16i-25j$. Then $|X^iY^j|\le2^{i+j}a^ir^j$ and

$$
 (a^ir^j)^{16} \le (2T_*-1)^j u^{\max(t,0)}/l^{\max(-t,0)}.
$$

The verifier rounds the right-hand 16th root up, multiplies by $2^{i+j}|c_{ij}|$ and sums. For each certificate this sum is strictly below $29^v$. Therefore the integer $C(X,Y)$ would be zero, contradicting its odd parity. The verifier checks both parities, the complete union of the signed size ranges and all 740 samples with Python's standard library. The two ranges are $[840,8629188747598184440949]$ and $[8629188747598184440949,645129947057818602659223369639244637]$.

Finally assume $29\mid F$. The certificate gives $e=v_{29}(F)=1$. The two shifted congruences in [the alternating-word calculation](67-alternating-power-pell-words.md#two-shifted-valuation-identities), at $k=4$, give

$$
 R^2-1\equiv8F^4,\qquad R^2(P-1)-1\equiv-2F^4\pmod{29^5},
$$

since $A^2\equiv R^2\equiv1\pmod{29}$ and $29^5\mid T$. Subtraction gives $P-2\equiv-10F^4\pmod{29^5}$. Both leading coefficients are units at 29. Also $A^2R^2=(1-F)^2$ gives $A^2-1\equiv-2F\pmod{29^2}$, which gives the third valuation. Existence of an exact positive row at index 739 remains open.

The verifier also checks the digit matrices and inverse parameter at all 740 samples. [Standalone verifier](../scripts/benchmark_trace_739_disks.py) · [Compressed coefficients](../scripts/data/period_nine_base_739.json.xz) · [Finite-difference principle](../lean/PellTraceInterpolation.lean)

## What remains when $29\parallel F$

Put $U_4=(P-2)/29^4$ and $U_5=(4(P-2)+5(R^2-1))/29^5$. On this part of the signed integral trace $U_5$ has valuation zero and $U_4\bmod29\in\{2,3,11,14,17,19,21\}$. The fifth-order formula at $k=4$ gives $4(P-2)+5(R^2-1)\equiv-18F^5\pmod{29^6}$. On each of the two branches over $\mathbf Z_{29}$, $U_4$ takes the values of $-10(\mathbf Z_{29}^\times)^4$ four times each, and $U_5$ takes each unit once. [All-length calculation](67-alternating-power-pell-words.md#one-further-term-at-every-half-length)

### Which 29-adic values occur

On the fixed trace the reciprocal rational parameter is $x=A/K$. Define

$$
 L=1+6x^2+4Tx^3+(T^2+1)x^4,\qquad
 B=1+10x^2+10Tx^3+5(T^2+1)x^4+(T^3+2T)x^5,
$$

$$
 W=1+Tx-x^2,\quad J=(WL^2-B^2)/x,\quad
 A=xB^3/L^4,\quad R=JL^4/B^5,\quad P=B^4/L^5,\quad F=WL^2/B^2.
$$

Here $J$ is an integer polynomial. On a 29-adic trace row the Pell discriminant makes $P$ a unit. If $29\mid A$ then $K\equiv1\pmod{29}$. If $A$ is a unit and $29\mid K$, the terminal Appell identity would force $B_5(0,0)\ne0\pmod{29}$, whereas it vanishes. Hence $K$ is a unit throughout, and $L=P^3/K^4$, $B=P^4/K^5$ are units. Thus $29\mid F$ forces $x\equiv\sigma=\pm1\pmod{29}$. At either residue $L=8$, $B=16$ modulo 29, and $dF/dx=-\sigma/2\bmod29$. Hensel lifting gives one row on each disk for **every** $F\in29\mathbf Z_{29}$. In particular, if $n\ge2$, the number of trace rows modulo $29^n$ with $29\parallel F$ is exactly $56\cdot29^{n-2}$. This works at $n>739$ with the full $T$ in the chart.

To check the claimed images and derivatives after division by 29, set $x=\sigma+29z$. The denominators of the chart are 29-adic units for every $z$. Coefficientwise in the local series, at $T=0$ put $y=1-x^2$. Then $L=8-8y+y^2$ and $B=16-20y+5y^2$. Direct expansion gives

$$
 F=y/4+y^2/8+O(y^3),\quad P-2=-5y^4/128-9y^5/128+O(y^6),\quad
 R^2-1=y^4/32+27y^5/512+O(y^6).
$$

For the last expansion use $J^2=(1-y)(4-y)^2(64-96y+36y^2-y^3)^2$. Changing $T$ from zero to $\pm T_*$ changes the numerators by multiples of $29^{739}$. Hence $U_4$ and $U_5$ are integral rational functions of $z$ on these disks with unit denominators, after the displayed powers of 29 are canceled from their numerators. Their reductions as functions with their formal derivatives are

$$
 F/29\equiv-\sigma z/2,\qquad U_4\equiv-5z^4/8,
 \qquad U_5\equiv-18(-\sigma z/2)^5\pmod{29}.                            \tag{L}
$$

The annulus corresponds to unit $z$. All three derivatives there are units. Fourth powering on the residue units has fibers of size four and fifth powering is a permutation since $\gcd(5,28)=1$. Every simple residue root lifts uniquely to each later precision. This proves the valuation, both asserted 29-adic images, and the bijection with $F/29$ separately on each disk.

### Rational exact points satisfying the local and real conditions

Fix a sign disk and any compatible finite precision on it, for example a prescribed unit value of $F/29$, or a prescribed unit value of $U_5$ modulo an arbitrary power of 29. Let $S$ be any finite set of rational primes. **Infinitely many rational points on the exact trace $T=T_*$ are integral at every prime in $S$, realize the prescribed 29-adic datum, and have $10^{25}<A,|R|<10^{27}$.** Each sign of $R$ can be specified. At every prime of $S$ other than 29, $P$ can also be taken to be a unit.

For the real place evaluate the four digit matrices at $(u,u)$ and $(u,-u)$ for $u=10^{25}$ and $10^{27}$. The first trace in each branch is below $T_*$ and the second above it. The intermediate value theorem gives an interior real point with the prescribed sign and both coordinates in the indicated interval. In the coordinate $w=K/A$ the consecutive Appell values at that point are nonzero since $A,P\ne0$. Continuity gives a nonempty open interval of $w$ with the same strict inequalities. Shrinking it to avoid zero gives an open interval in $x=1/w$.

At 29 choose the open disk of parameters just proved to exist. At other primes in $S$ take $x$ sufficiently close to zero. There the formulas give $L,B\equiv1$ and $P\equiv1$. The inverse formulas give rational exact trace $T_*$ for every rational parameter where they are defined. For an elementary approximation argument combine the finitely many restrictions into $x\equiv c\pmod M$ locally using CRT. Take positive denominators $d\equiv1\pmod M$ tending to infinity. The rationals $n/d$ with $n\equiv c\pmod M$ become dense in the specified real interval with mesh $M/d$. This gives infinitely many distinct parameters and therefore infinitely many distinct points by the rational inverse. Picking $x\equiv0\pmod2$ also makes $A,R$ even at 2.

There is a complementary assertion for genuine integral words. For any fixed integer modulus $m$ one can choose positive even $(A,R)$, or positive even $A$ and negative even $R$, on the chosen annulus with the trace congruent to $T_*$ modulo $m$. Prescribe the 29-adic pair to sufficient precision. At the part of $2m$ prime to 29 prescribe $(A,R)=(0,T_*)$ modulo that part and take integral CRT representatives with the desired signs and arbitrarily large magnitudes. Other primes dividing $m$ have $P\equiv1$, and 29 has $P\equiv2$. The positive words and the signed-to-positive six-digit realizations are genuine continued-fraction periods at their resulting traces. These local and rational existence results leave global integrality at the exact trace open.

The verifier constructs two rational points, one with each real sign, and multiplies their rational digit matrices to check the exact trace. Their reduced parameters have 2,268-bit denominators. Both give $F\equiv87\pmod{29^4}$, have even coordinates at 2 and have $P$ a unit at $2,3,5,7,13,29$. The same verifier checks all 1,624 unit parameter classes at two normalized residue digits and four Newton lifts modulo $29^{751}$. [Exact rational and local controls](../scripts/benchmark_trace_annulus.py)

## The exact denominator after an integral first coordinate

The rational points above leave a global integrality condition. On the chart at any even trace $T=2U$, write $w=K/A=a/b$ in lowest terms with $b>0$ even. This includes every nonaxial even integral row, since $K\equiv1\pmod A$. Let $B=b^4B_4(a/b,T)$ and $C=b^5B_5(a/b,T)$ be the homogeneous Appell values, with $BC\ne0$. Set $N=U^2+1$, $X=a+Ub$ and $g=\gcd(X,N)>0$. If the first coordinate $A=bC^3/B^4$ is integral, then
$$
 g^2\mid N,\quad B=g^3,\quad C=g^4 h,\quad A=bh^3,\quad K=ah^3,\quad P=gh^4.
$$
Write $t=X/g$, $m=N/g^2$ and $n=t^2-mb^2$. The remaining coordinates are $F=n/h^2$ and $R=(n-h^2)/(bh^5)$. The **reduced denominator of $R$ is exactly $|h|^5$**. In particular both coordinates are integral exactly when $h=\pm1$ under the stated first-coordinate hypothesis. Since $B=(a^2+b^2)^2+(2Ub^2+2ab)^2>1$, every primitive parameter in this chart with $\gcd(a+Ub,U^2+1)=1$ already fails first-coordinate integrality. At the trace 739 an integral point on this chart would therefore require the two homogeneous values to be $g^3$ and $\pm g^4$ for the same $g$. The list of such divisors $g^2\mid N$ is still undetermined.

### Proof of the denominator formula

Expand $(X+b\sqrt N)^i$ and subtract $U$ times its $\sqrt N$ coefficient from its rational part. For $i=4,5$ this gives
$$
\begin{aligned}
B&=X^4+6NX^2b^2+N^2b^4-4UbX(X^2+Nb^2),\\
C&=X^5+10NX^3b^2+5N^2Xb^4-Ub(5X^4+10NX^2b^2+N^2b^4).
\end{aligned}
$$
In the original variables $B=(a^2+b^2)^2+(2Ub^2+2ab)^2>0$. Both $B,C$ are coprime to $b$ by reduction modulo $b$, and both are odd. At a prime $q\mid B$, integrality of $A$ gives $4v_q(B)\le3v_q(C)$. The consecutive resultant in Note 67 forces $q\mid N$. Reducing both displayed expressions modulo $q$ then forces $q\mid X$, because $q\nmid Ub$ and $X-4Ub$, $X-5Ub$ cannot both vanish. Conversely $q\mid g$ implies $q\mid B$.

At any such prime put $\alpha=v_q(X)$ and $\nu=v_q(N)$. If $2\alpha<\nu$, the term $-4UbX^3$ gives $v_q(B)=3\alpha$ and $v_q(C)\ge4\alpha$. If $2\alpha>\nu$, all terms in $B$ have valuation greater than $3\nu/2$, while $-Ub^5N^2$ gives $v_q(C)=2\nu$. The latter case contradicts integrality. At equality $2\alpha=\nu$, write $X=q^\alpha x$ and $N=q^{2\alpha}m_0$. An increase beyond $3\alpha$ in $v_q(B)$ would require $x^2\equiv-m_0b^2\pmod q$. Substitution in $C/q^{4\alpha}$ gives a unit since $5-10+1=-4$ and $q$ is odd. Hence $v_q(B)=3\alpha$ and again $v_q(C)\ge4\alpha$. In all allowed cases $v_q(g)=\alpha$ and $2\alpha\le\nu$, establishing $B=g^3$, $g^2\mid N$, and $h=C/g^4\in\mathbf Z$. Formula (6) of Note 67 gives the displayed coordinates.

The gcd defining $g$ and these valuations imply $\gcd(t,m)=1$, while $\gcd(g,b)=\gcd(n,b)=\gcd(h,b)=1$. If an odd prime divided both $n$ and $h$, then $t^2\equiv mb^2$ and $t$ would be a unit there. The expression for $C/g^4$ reduces to $16t^4(gt-Ub)=16t^4a$. Thus that prime would divide $a$. This contradicts $g^2n=a^2+2Uab-b^2$ and $\gcd(a,b)=1$. Also $h$ is odd, so $\gcd(n,h)=1$. Finally $g^3=B\equiv a^4$ and $g^4h=C\equiv a^5\pmod b$, giving $h^2\equiv a^2/g^2\equiv n\pmod b$. Canceling $b$ in $R$ proves the assertion.

For $T=478$, $w=29/2$ gives $g=169$, $h=5$, $A=250$, $R=-12/3125$. On a positive row at $T=102566070053086131298$, the point $w=281155248267/2$ gives $A=54$ and $R=4/243$, with $h=3$. The checker multiplies the rational digit matrices in both cases. [Homogeneous Appell identities and resultant](67-alternating-power-pell-words.md#the-exact-consecutive-resultant) · [Exact denominator controls](../scripts/benchmark_trace_annulus.py)
