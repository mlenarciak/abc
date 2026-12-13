# A modular-degree criterion for the Mordell benchmark

Let $j\ge0$, $b=227+256j$, $x=29^b$ and $z=(13x)^2$. Write $z+1=DY^2$ with $D$ positive squarefree and $Y>0$, and put $d=D/2$. Here $D\equiv2\pmod8$, and every prime dividing $d$ is $1\pmod4$ and prime to $2\cdot3\cdot13\cdot29$. Call an index exceptional if some prime $p$ satisfies $p^2\mid z+1$ and $p^4\ge x^3$. Such an index satisfies $D^2\le170^2x$. Indeed $p\mid Y$, whence $Dp^2\le169x^2+1\le170x^2$. Square and use $p^4\ge x^3$. Thus any uniform $D\gg x^{1/2+\eta}$ with fixed $\eta>0$ proves finiteness of the exceptional indices. [Lean proof](../lean/BenchmarkDescent.lean)

**A sufficient conditional bound.** For the quadratic twist $B^{(d)}$ defined below, let $\delta_{1,N}$ be the modular degree of its optimal elliptic quotient of $J_0(N)$, with $N=96512d^2$. If some fixed $\theta<11/4$ satisfies $\delta_{1,N}\ll_\varepsilon N^{\theta+\varepsilon}$ on this progression for every $\varepsilon>0$, the exceptional indices are finite. The same criterion holds for the optimal quotient degree $\delta_{377,256d^2}$ of the corresponding Shimura Jacobian. This degree argument assumes the two bounds as alternative inputs. [Note 00](00-effective-abc.md) proves finiteness directly from effective abc. At exponent two the rational curve comparison would give $D\gg_\varepsilon x^{2-\varepsilon}$ on this progression. [Lean exponent transfer](../lean/RamifiedTwist.lean) · [Endpoint calculation](13-prime-support.md)

## Local data and the two elliptic curves

Take $B:y^2=X^3+2YDX^2+zDX$. Direct substitution gives
$$
\Delta_B=64z^2D^3,\qquad c_4=16D(z+4),\qquad j(B)=64(z+4)^3/z^2.
$$
At 13 and 29, $c_4$ is a unit and the fibers are multiplicative of types $I_4,I_{4b}$. At $p\mid d$, $v_p(\Delta)=3$ and $v_p(c_4)=1$, giving type III. This includes $p\mid\gcd(D,Y)$. For instance, at $b=5603$, $z+1\equiv375\pmod{625}$, so $5$ divides both. At 2 the singular point is the origin, $v_2(a_6)\ge2$ and $v_2(b_8)=2$. Tate's algorithm gives type III, and Ogg's formula gives conductor exponent $9+1-2=8$. Everywhere else the discriminant is a unit. The displayed equation is minimal at the multiplicative primes by $c_4$, and elsewhere by $v_p(\Delta)<12$. This proves $N=2^8\cdot13\cdot29\,d^2$. [Lean invariant identities](../lean/BennettSkinnerFrey.lean) · [Tate algorithm, Cremona, Chapter III, §3.2](https://johncremona.github.io/book/fulltext/chapter3.pdf) · [Eight factored examples](../scripts/ramified_twist.gp)

The positive odd fundamental discriminant $d$ gives an unramified character away from $d$. At $p\mid d$ twisting raises $v_p(\Delta)$ from 3 to 9, giving a minimal type III* equation and the same conductor exponent 2. At other primes the minimal discriminant valuation is preserved by unramified twisting, as can be checked after unramified base change of Néron models. Thus $B^{(d)}$ has the same $N$ and its minimal discriminant is $d^6\Delta_B$. Write $P(f)$ for the unaveraged squared Petersson norm, $\Omega$ for the Euclidean covolume of the minimal Néron period lattice and $\beta(E)=\delta_E/c_E^2$ for the degree to the **specified** curve divided by its squared Manin constant. The twisted Fourier coefficients have the same absolute values at all indices: both primitive Euler factors at $p\mid d$ equal one. Rankin–Selberg unfolding at equal level gives equal $P$. The complex twist rescales the minimal differential by $1/\sqrt d$ in absolute value, hence $\Omega(B^{(d)})=\Omega(B)/d$. Integrating the area form gives
$$
\beta(E)=4\pi^2P(f_E)/\Omega(E),\qquad \beta(B^{(d)})=d\,\beta(B).
$$
The second equality refers to these two equations. The corresponding optimal degrees require the isogeny and Manin factors. [Esparza-Lozano–Pastén, Lemma 2.3 and (2.4)](https://www.ams.org/proc/2021-149-06/S0002-9939-2021-15376-8/S0002-9939-2021-15376-8.pdf#page=3) · [Full-level congruence exponents](10-projectors-and-twists.md)

## Size and threshold

At $j(B)\to+\infty$, the modular identities $j=q^{-1}+O(1)$ and $\Delta_{\rm an}=q(1+O(q))$ give $\Omega\sim2\pi\log j/\sqrt{|c_4|}$ for the indicated minimal differential. Thus
$$
\Omega(B)\sim\frac{\pi}{\sqrt2}\frac{\log(13x)}{13x\sqrt d}.
$$
For the primitive unitary symmetric square $L=L(1,\operatorname{Sym}^2 B)$, the Rankin–Selberg residue gives $P(f_B)\asymp d^2 L\,\varphi(d)/d$. At $p\mid d$ the two order-four inertia characters are distinct and Frobenius fixes them individually since $p\equiv1\pmod4$. The cross-product is the one-dimensional invariant with normalized Frobenius eigenvalue one. The local coefficient-square series is 1. Its correction relative to $\zeta(s)L(s,\operatorname{Sym}^2 B)/\zeta(2s)$ is $(1-p^{-s})/(1+p^{-s})$. The level-volume multiplier $1+1/p$ leaves $1-1/p$. The factors at the three fixed bad primes are bounded above and away from zero. The curve is non-CM by multiplicative reduction. Watkins gives $L\gg1/\log(2N)$, and the degree-three edge bound gives $L\ll_\varepsilon N^\varepsilon$ (fixed archimedean parameters and symmetric-square conductor polynomial in $N$). [Watkins, Lemma 3.4 and §§3–4](https://arxiv.org/pdf/math/0408126#page=8) · [Li, Theorem 2](https://arxiv.org/pdf/0904.0850#page=7)

Consequently the two-sided estimates, with arbitrarily small losses in the exponent of $d$, are
$$
\beta(B)=d^{5/2+o(1)}\frac{x}{\log(2x)},\qquad
\beta(B^{(d)})=d^{7/2+o(1)}\frac{x}{\log(2x)} .
$$
Each isogeny class on the progression has two members linked by a 2-isogeny, as shown below. Néron differential multipliers of the isogeny and its dual are integers with product 2. Their period areas differ by a factor in $[1/2,2]$, so the two-sided estimates apply to the **normalized** optimal degree too. The actual optimal degree is at least this normalized value by Manin integrality. [Esparza-Lozano–Pastén, Lemma 2.3](https://www.ams.org/proc/2021-149-06/S0002-9939-2021-15376-8/S0002-9939-2021-15376-8.pdf#page=3)

For $k=5/2$ or $7/2$, the assumed upper bound yields $x/\log(2x)\ll_\varepsilon d^{2\theta-k+\varepsilon}$. At an exceptional index $x\ge(2d/170)^2$, and $x/\log(2x)$ is eventually increasing. Thus the respective degree lower exponents on exceptional indices are $9/4$ and $11/4$ in $N$. The fields on the progression are distinct, so $d$ tends to infinity. Alternatively the assumed bound itself bounds $x$ for bounded $d$. At $\theta=2$ on the twist, absorbing $\log(2x)\ll_\alpha x^\alpha$ gives $D\gg_\varepsilon x^{2-\varepsilon}$. Conversely, if $D\gg x^s$ with $s>1/2$, the two-sided formula gives $\beta(B^{(d)})\ll_\varepsilon N^{7/4+1/(2s)+\varepsilon}$, a strict saving below $11/4$. Thus for the **normalized** degree a strict power saving is equivalent to the target cofactor growth. Taking Theorem 1.1 of the November 2026 Chi–Liu–Nie preprint as an external input, the optimal curve has absolute Manin constant one. The converse then holds for the actual optimal degree as well. All moving primes have additive reduction, so a semistable-only upper bound would require a further argument. [Concrete exceptional-prime inequality in Lean](../lean/RamifiedTwist.lean) · [Distinct fields](12-supported-pell-units.md) · [Chi–Liu–Nie, Theorem 1.1](https://arxiv.org/pdf/2610.25672v2#page=2)

## Exactly what the two multiplicative primes remove

For $B$ and separately for $B^{(d)}$, put $a=\delta_{1,N}$ and $h=\delta_{377,256d^2}$. These are the polarization scalars of their respective optimal elliptic quotients. On the full progression,
$$
v_\ell(a)=v_\ell(h)+v_\ell(b)\quad(\ell\text{ odd prime}),\qquad b/8\le a/h\le16b .
$$
The point $(0,0)$ gives a 2-isogeny from $B$ to $\widehat B:y^2=X^3-4YDX^2+4DX$. Their quadratic factors have discriminants $4D,16zD$, respectively. Both are nonsquares, so the dual curve also has just one rational order-two point. A cyclic rational 4-isogeny would require a second order-two subgroup on the quotient. For each odd prime on Mazur's list, one of $7,17,257$ is good with irreducible Frobenius characteristic polynomial modulo that prime. The finite check is independent of the twist sign. The proxy $Y=1,D=z+1$ differs by the local unit twist $Y$ at each test prime. Periodicity of $29^{512}$ propagates the check to every $j$. Rational twists preserve stable lines. Cancelling full prime torsion from a noncyclic isogeny leaves a cyclic isogeny, so these two vertices exhaust the rational isogeny class. [Square and Frobenius certificates](../lean/BennettSkinnerFrey.lean) · [Mazur, Theorem 1](https://www.math.columbia.edu/~goldfeld/Mazur-Goldfeld1978.pdf)

Write $A_1,A_{377}$ for the two optimal targets, possibly different vertices, and $c_p$ for the **geometric** component order. Pastén's Proposition 6.13 applies with arbitrary $M$ coprime to 377 and gives
$$
a/h = \frac{c_{29}(A_1)c_{13}(A_{377})}{i_{29}^2 j_{13}^2}.
$$
The dual discriminant is $4096zD^3$ and its $c_4$ is a unit at 13 and 29. Thus $c_{29}(A_1)\in\{2b,4b\}$ and $c_{13}(A_{377})\in\{2,4\}$, also after the unramified local twist. The cokernel order $j_{13}$ divides $c_{13}(A_{377})$. The proof of Lemma 6.14 shows its cyclic image counterpart $i_{29}$ divides $r+1-a_r$ at every good $r$. At 3 and 7 one has $z=1$ and $DY^2=2$ in the residue field. For $B$ and its twist, the possible point counts at 3 are 2 and 6, and the count at 7 is always 8. Therefore $i_{29}\mid2$. All factors in the formula other than $b$ are powers of two. Also $c_{13}/j_{13}^2\ge1/c_{13}\ge1/4$, which proves the displayed bounds. Since $b=\log x/\log29$, the transfer removes one logarithm. [Pastén, Proposition 6.13 and proof of Lemma 6.14, pp. 30–31](https://arxiv.org/pdf/1705.09251#page=30) · [Lean point counts, component bounds and odd valuations](../lean/ShimuraDegree.lean)

The earlier Mordell curve, its restriction of scalars and its quartic twist have different degrees and levels. Their conductors, characters and thresholds are given in the [Mordell and quartic comparison](14-mordell-quartic.md).
