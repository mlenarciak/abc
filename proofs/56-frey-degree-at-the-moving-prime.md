# A modular-degree criterion at the moving multiplicative prime

Let $b=227+256j$ with $j\ge0$, $x=29^b$, $U=13x$ and $F=U^2+1$. An exceptional row admits a prime p with $p^2\mid F$ and $p^4\ge x^3$. Consider the elliptic curve E given by y²=X(X−1)(X+U²). If its optimal modular degree satisfies $\delta_{\rm opt}\ll_\varepsilon N^{\theta+\varepsilon}$ on this progression for some fixed $\theta<13/5$ and every $\varepsilon>0$, the exceptional rows are finite. The argument here takes this upper bound as an input. [Note 00](00-effective-abc.md) takes a direct route through abc. The conductor is $N=6032\operatorname{rad}(F)$, and every odd bad prime has multiplicative reduction.

## Local calculation

Write t=U². The invariants of E are Δ=16t²F² and c₄=16(t²+t+1). Every odd prime dividing tF therefore gives minimal multiplicative reduction. At primes dividing U the tangent cone at (0,0) is $y^2=-X^2$. Both 13 and 29 are 1 modulo 4, so these fibers are split. At 2, replace X by X′+1 and y by y′+X′. The resulting coefficients are a₁=2, a₂=F, a₃=a₆=0, a₄=F. Since v₂(F)=1, v₂(b₈)=v₂(−F²)=2. Tate's type-III test applies. The equation is minimal since v₂(Δ)=6<12. Ogg's formula gives f₂=6+1−2=5. Hence on **all** rows $N=12064\operatorname{rad}_{\rm odd}(F)=6032\operatorname{rad}(F)$. [Cremona, Chapter III, §3.2](https://johncremona.github.io/book/fulltext/chapter3.pdf)

On an exceptional row write F=mp². Then $v_p(F)=2$ exactly because $p^3\ge x^{9/4}>170x^2$. Every odd q|F splits in Q(i), and the tangent cone of the reduced E at (1,0) is y²=(X−1)², so each such fiber is split multiplicative. Translating a root r to the origin gives X(X²+aX+c) with a=3r+t−1 and c=3r²+2(t−1)r−t. The 2-quotient has coefficients −2a and a²−4c, hence discriminant 256c(a²−4c)². For r=0,1,−t these discriminants are respectively −256tF⁴, 256Ft⁴, 256tF. They are minimal at odd bad primes (split multiplicative), directly by the invariant c₄ of the quotient, which reduces to a unit at each. At 2 their valuations are 12,9,9. A nonminimal first model would have good reduction, incompatible with isogeny invariance of the conductor. Thus their types at p are I₈,I₂,I₂, with split Tamagawa numbers 8,2,2. The center has type I₄. In particular |Δ|=256U⁸F on the r=1 neighbor.

Each neighbor has exactly one rational order-two point since the discriminant of its quadratic factor is 16c and c equals −t, F, tF respectively. F is strictly between t and (U+1)². For odd primes on Mazur's list, the characteristic-polynomial discriminant $a_q^2-4q$ is a nonsquare modulo the following respective primes ℓ at the indicated good $q\ne\ell$.

| $q$ | $a_q$ | ℓ excluded |
|---|---:|---|
| 3 | 0 | 5,11,17 |
| 7 | 0 | 3,13,19 |
| 17 | 2 | 7,43,67,163 |
| 257 | −14 | 37 |

Direct point counts on the initial row give the traces. They persist by $29^{512}\equiv1$ at these four primes. Odd ℓ-torsion is preserved across 2-isogenies. These tests and the unique order-two points on the leaves give the four-member rational isogeny class, a star. Any two members are joined by an isogeny of degree at most four, giving area ratios in [1/4,4] by the integral Néron differential multipliers of dual isogenies. [Mazur, Theorem 1](https://www.math.columbia.edu/~goldfeld/Mazur-Goldfeld1978.pdf)

## Conductor and modular degree

Write m=2df² with d squarefree. Since $N=12064p\operatorname{rad}(df)$, we have $N\le12064pdf$. Now $(pdf)^2=dF/2$ and $pdf=F/(2pf)$. Consequently
$$
 N\le12064\min(\sqrt{85d}\,x,\;85 x^{5/4}/f).
$$
The $r=1$ neighbor has $|\Delta|$ asymptotic to a fixed multiple of $x^{10}$, so its Szpiro ratio has liminf at least 8 on hypothetical unbounded exceptional rows, and at least 10 if $d=x^{o(1)}$. Equality in the latter lower bound would require additional control on rad(df).

For the center the modular invariant $j(E)\sim256U^4$ and $\sqrt{c_4}\sim4U^2$. Its minimal period lattice has Euclidean area $\Omega\sim 2\pi\log j(E)/\sqrt{c_4}\sim2\pi\log U/U^2$. Write P(f) for the unaveraged Petersson norm. At odd bad q the local coefficient-square series and the primitive unitary symmetric square both have factor $(1-q^{-s-1})^{-1}$. Relative to $\zeta(s)L(s,\operatorname{Sym}^2)/\zeta(2s)$ the correction at $s=1$ is $(1+1/q)^{-1}$, canceled by the level-volume factor 1+1/q. At 2 the correction is bounded above and away from zero (fixed conductor and finite local Euler-factor possibilities). Thus $P(f)\asymp N L(1,\operatorname{Sym}^2 E)$. The curve has multiplicative reduction and is non-CM. Watkins gives $L\gg1/\log(2N)$. For the optimal curve, $\delta/c_E^2=4\pi^2P(f)/\Omega$. The integrality of $c_E$ and the area comparison yield
$$
 \delta_{\rm opt}\gg \frac{N x^2}{\log(2x)\log(2N)}
       \gg_\varepsilon f^{8/5}N^{13/5-\varepsilon}
$$
on exceptional rows. Here $N\gg p\ge x^{3/4}$ absorbs the logarithms. If $d=x^{o(1)}$, the first conductor estimate gives $\delta_{\rm opt}\ge N^{3-o(1)}$. [Watkins, Lemma 3.4 and §§3–4](https://arxiv.org/pdf/math/0408126) · [Esparza-Lozano–Pastén, Lemma 2.3](https://www.ams.org/proc/2021-149-06/S0002-9939-2021-15376-8/S0002-9939-2021-15376-8.pdf#page=3)

An independent modular-degree upper bound $\delta_{\rm opt}\ll_\varepsilon N^{\theta+\varepsilon}$ for this family with $\theta<13/5$ would prove finiteness. Since $N=6032\operatorname{rad}(F)$, that input forces $\operatorname{rad}(F)\ge x^{2/(\theta-1)-o(1)}$ when $1<\theta<13/5$. Thus it yields a fixed power gain above $x^{5/4}$, enough to contradict the exceptional radical bound. A direct proof of this radical gain would already suffice. The ABC prediction for 1+U²=F is the stronger $\operatorname{rad}(F)\ge x^{2-o(1)}$, since U has fixed prime support. This family retains p at a split multiplicative prime, but its conductor sees only the radical. The input must control degree from above or radical from below independently of the height-radical reformulation. Fixed level at 2 still has exponent five, so a theorem restricted to globally semistable curves would require a transfer at 2. For comparison, Note 09 uses a different twist whose normalized degree is $d^{7/2+o(1)}x/\log(2x)$ at level 96512d² and already grows faster than any fixed power of its level for $d=x^{o(1)}$ along unbounded rows. [Note 09](09-quartic-twist-and-bennett-skinner-frey.md)

## Arithmetic checks

Run `gp -q scripts/benchmark_frey_degree.gp` from the repository root. The script checks the local data and traces on b=227,483,739, the nonsquare tests for all odd primes on Mazur's list, and the minimal discriminants and Tamagawa numbers for simple and square divisors. The square-divisor control uses U=99 and p=13, outside the benchmark. The simple-divisor control uses U=377 and p=5. Neither supplies an exceptional prime. [PARI checker](../scripts/benchmark_frey_degree.gp)
