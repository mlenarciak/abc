# Which squarefree kernels can occur in the integer quartic?

Write $a^4+b^4=2dh^2$ for coprime odd $a>b>0$ with $3\nmid ab$, where $d$ is squarefree. There is a computable necessary condition for $d$ that combines the two norm equations of Note 21 with a classical theorem of Tunnell. **Of the 24,913 candidates $1<d\le10^6$ supported on primes $1\bmod8$, exactly 878 pass all three tests and the condition at 3.** A passing kernel still needs a rational point on the specified quartic. [Norm equations](21-moving-kernel-descent.md) · [Exact enumeration](../scripts/moving_primes.gp)

## What the central zero detects

The point associated to $(a,b)$ in Note 20 has infinite order on $y^2=x^3+4d^2x$. The quotient of $C_d:y^2=x^3-d^2x$ by $(0,0)$ is this curve. Thus $C_d$ has positive rational rank and $d$ is a congruent number. For positive odd squarefree $d$ define
$$R_c(d)=\#\{(x,y,z)\in\mathbf Z^3:x^2+2y^2+cz^2=d\},\qquad T(d)=2R_{32}(d)-R_8(d).$$
Tunnell's theorem gives $T(d)=0$ for every represented $d$, and identifies $T(d)=0$ with $L(C_d,1)=0$. The functional equation has sign $+1$ since $d\equiv1\bmod8$. Thus the analytic rank of every represented kernel is at least two. [Nontorsion certificate](20-counting-moving-primes.md#every-represented-kernel-has-infinitely-many-admissible-pairs) · [Tunnell, theorem and Corollary 1, pp. 323–325](https://sites.math.rutgers.edu/~zeilberg/EM22/JT1983.pdf#page=2) · [Root number, Tian, introduction](https://doi.org/10.1073/pnas.1216991109)

For every prime $p$, $T(d)=0$ is also equivalent on this family to $\operatorname{corank}_{\mathbf Z_p}\operatorname{Sel}_{p^\infty}(C_d)\ge2$. A nonzero central value gives rank zero and finite Sha. The CM rank-zero converse gives the reverse implication from Selmer corank zero. The $p$-parity theorem makes the corank even. The deduction of **ordinary** rank at least two from a represented point would additionally require ruling out odd divisible corank in $\operatorname{Sha}[p^\infty]$. [Burungale–Tian, Theorem 1.1 and (1.1) in rank zero](https://arxiv.org/pdf/2506.03465#page=1) · [Dokchitser–Dokchitser, Theorem 1.4](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n1-p11-p.pdf#page=3)

There is a geometric reason to look beyond a second universal point. Put $D=t^4+1$. The generic curve $y^2=x^3+D^2x$ has **rank exactly one over $\mathbf Q(t)$**. Over the smooth curve $C:z^2=t^4+1$ a section becomes a map to $E:y^2=x^3+x$, anti-invariant under $z\mapsto-z$. Using $(0,1)$ as basepoint, each map induces a homomorphism $\operatorname{Jac}(C)\to E$. The constant maps in this subgroup take values in $E[2]$. The section $(Dt^2,D^2t)$ gives the nonconstant map $(t,z)\mapsto(t^2,tz)$ and hence an isogeny from the genus-one Jacobian to $E$. Since $\operatorname{End}_{\mathbf Q}(E)=\mathbf Z$ (conjugation sends the CM generator $i$ to $-i$), the group of homomorphisms has rank one. This proves the claim and leaves open the behavior of individual specializations. [Jacobian universal property, Milne, Proposition 6.1](https://jmilne.org/math/CourseNotes/AV.pdf#page=110)

## Exact intersection and the counting implication

For each $d$, form both full right-hand sides from Note 21, including the symbols between distinct prime factors. Even at a single prime, replacing the first bit by $(p-1)/8\bmod2$ can discard a genuine solution. At $d=313$ that substitute is one, while both true bits vanish and $5^4+1=2\cdot313$. At the same kernel $R_8=32$ and $R_{32}=16$. The exact census uses the signed sum of the binary representation counts at $d-8z^2$ with weight $(-1)^z$ to compute $T$. [Lean witness](../lean/MovingPrimeBounds.lean) · [PARI code](../scripts/moving_primes.gp)

| Necessary conditions on $1<d\le M$ | $M=50{,}000$ | $M=1{,}000{,}000$ |
|---|---:|---:|
| Squarefree and all prime factors $1\bmod8$ | 1,479 | 24,913 |
| Both norm equations | 693 | 11,489 |
| Tunnell zero | 206 | 2,178 |
| Both norm equations and Tunnell zero | 175 | 1,752 |
| Also $d\equiv1\bmod3$ | 89 | 878 |

Let $S(M)$ be the count in the last row. If $S(M)\ll_\eta M^{t+\eta}$ for a fixed $0<t<1$ and every $\eta>0$, then for $X\le a\le2X$ and $h\ge Y\ge1$ the number of admissible pairs satisfies
$$
 \ll_\eta X^\eta\left(\frac{X^2}{Y}+X^{4t/(1+2t)}\right).
$$
Indeed up to $h\le B$ the root-class spacing estimate of Note 25 gives $\ll_\eta X^\eta(X^2/Y+B)$ by dyadic summation. Above $B$, the kernel satisfies $d\ll X^4/B^2$. Each kernel contributes $\ll_\eta X^\eta$ by Note 20. Balance $B=(X^4/B^2)^t$ and absorb the auxiliary arbitrarily small losses. For $t=3/4$ this gives $6/5$ as the second exponent. A power saving in $S(M)$ remains open. [Shell estimates](25-prescribed-linear-powers.md#what-holds-for-almost-every-target) · [Uniform count per kernel](20-counting-moving-primes.md#counting-each-squarefree-kernel) · [Lean exponent comparison](../lean/MovingPrimeBounds.lean)

## A lower bound from actual solutions

The number of distinct admissible kernels through $M$ with $h=1$ is asymptotic to $C\sqrt M$ for some $C>0$. Apply Stewart–Xiao's Theorem 1.1 to the integral binary quartic
$$
 F(u,v)=\frac{u^4+(u+6v)^4}{2}.
$$
It is positive away from the origin, has nonzero discriminant and is irreducible by the invertible rational change of variables from $X^4+Y^4$. Its value at $(1,0)$ is one. The theorem's degree condition (1.4) holds at $(k,r)=(2,4)$. If $F(u,v)>1$ is squarefree, $u,u+6v$ are odd and prime to 3, since a common factor 2 or 3 would give a square factor of $F$. No other common prime is possible either. Ordering their absolute values gives an admissible pair. Conversely the two coordinates of any admissible pair may be signed to agree modulo 6, giving such an $F(u,v)$. Thus $S(M)\gg\sqrt M$, even if every height-independent necessary condition is imposed. [Stewart–Xiao, Theorem 1.1](https://arxiv.org/pdf/1612.00487#page=2)

These kernels also give a lower bound with **large** square parts. For every sufficiently large $X$, in a window $cX\le a'\le CX$ with absolute positive constants there are $\gg X^{2/9}$ distinct kernels represented by pairs with $h'\asymp X^{16/9}$. To see this, take the squarefree values from $M/2<d\le M$ above. For each corresponding pair $(a,b)$ write
$$\begin{aligned}
 U&=a(a^8-6a^4b^4-3b^8), & V&=b(3a^8+6a^4b^4-b^8),\\
 L&=a^{16}+28a^{12}b^4+6a^8b^8+28a^4b^{12}+b^{16}.
\end{aligned}$$
The polynomial identity $U^4+V^4=(a^4+b^4)L^2$ is kernel-checked. Both $U,V$ have exact valuation three at 2. At an odd common prime neither $a$ nor $b$ could vanish. Writing $z=a^4/b^4$ there, the two vanishing quadratics would give $8(3z+1)=0$ by subtraction. Multiplying the first equation by 9 and substituting $3z=-1$ gives $-8=0$. Thus $\gcd(U,V)=8$. The two primitive coordinates $|U|/8,|V|/8$ remain prime to three by reduction modulo 3. Their square part is exactly $L/64$, an integer since its square times squarefree $2d$ is integral. They cannot coincide for $d>1$. As $a^4\asymp d$ and all coefficients of $L$ are positive, $h'\asymp d^4$ and the largest coordinate is $\asymp d^{9/4}$. Set $M=X^{4/9}$. Different kernels give different pairs. At $(5,1)$ the third pair is $(241795,146953)$ with $h'=2491034209$. [Tripling formulas](25-prescribed-linear-powers.md) · [Polynomial identity and numerical certificate](../lean/MovingPrimeBounds.lean)

At this scale the family attains the order $X^2/Y$ for $Y\asymp X^{16/9}$ as a lower bound. Testing the integer abc inequality on its members also requires the radical of the four linear factors. [Integer endpoint](15-integer-abc-and-finite-exceptions.md)
