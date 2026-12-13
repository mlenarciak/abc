# The benchmark Pell unit has index one

Let $U=13^a29^b$ for any nonnegative integers $a,b$, and write $U^2+1=DY^2$ with $D$ squarefree and $Y>0$. Then $U+Y\sqrt D$ is the fundamental unit greater than one at the positive real embedding of the **maximal order** of $\mathbf Q(\sqrt D)$. Distinct pairs $(a,b)$ therefore give distinct fields. The statement includes the benchmark $U=13x$, $x=29^{227+256j}$.

Since $U$ is odd, $Y$ is odd and $D\equiv2\bmod8$. The maximal order is $\mathbf Z[\sqrt D]$. A negative-norm unit greater than one is an odd power of the positive fundamental unit. If its exponent exceeds one, choose an odd prime divisor $t=2k+1$ of the exponent. Then $U+Y\sqrt D=(v+w\sqrt D)^t$, where $v,w$ are positive integers and $v^2-Dw^2=-1$.

Put $Q_k=U/v$ for this power. In general the real coordinate of $(v+w\sqrt D)^{2k+1}$ is $vQ_k$, with

$$
 Q_0=1,\quad Q_1=4v^2+3,\quad
 Q_{k+2}=(4v^2+2)Q_{k+1}-Q_k.
$$

Indeed the squares of the unit and its conjugate have product one and sum $4v^2+2$. The recurrence gives $Q_k\equiv 2k+1\bmod 4v^2$. Its consecutive differences are strictly greater than two for $v\ge1$, so $Q_k>t$ for $k\ge1$. Every prime divisor of $Q_k$ is 13 or 29, and thus $Q_k\equiv1\bmod4$. It follows that $t\equiv1\bmod4$.

If $t\mid Q_k$, the real coordinate of the $t$-th power modulo $t$ gives $0\equiv U\equiv v^t\bmod t$ by the binomial theorem in $\mathbf F_t[\sqrt D]$. Now $t\mid v$, and $Q_k\equiv t\bmod 4v^2$ shows $t^2\nmid Q_k$. Since $Q_k>t$, in all cases $Q_k$ has a prime divisor $q\ne t$. Also $q\nmid v$, by the same recurrence congruence. From $D Y^2\equiv1\bmod q$ we get a square root of $D$ in $\mathbf F_q$. The images of $v+w\sqrt D$ and its conjugate are nonzero there since their product is $-1$. Their ratio $r$ satisfies $r^t=-1$ because the sum of their $t$-th powers is $2U\equiv0\bmod q$. Also $r\ne-1$ because their original sum is $2v\ne0\bmod q$. Hence $r$ has order $2t$. This forces $2t\mid q-1$. The odd prime divisors of 12 and 28 are 3 and 7, in contradiction with $t\equiv1\bmod4$. This proves the assertion. The rational coordinate of the unique generator recovers $U$, proving injectivity.

The same proof works for any finite support of primes $q\equiv1\bmod4$ for which $q-1$ has no prime divisor congruent to 1 modulo 4. The Lean file checks the recurrence congruence, strict growth and the finite prime obstruction. PARI independently compares the trace and norm of the true maximal-order generator on $0\le a\le4$, $0\le b\le8$. [Lean](../lean/PellIndex.lean) · [45-case check](../scripts/pell_units.gp) · [PARI/GP 2.15, §3.8, quadunit](https://pari.math.u-bordeaux.fr/pub/pari/manuals/2.15.5/users.pdf#page=221)

The two support restrictions have separate small counterexamples when each is dropped. The prime 7 has $7-1=6$ and $(1+\sqrt2)^3=7+5\sqrt2$. The prime 41 is $1\bmod4$, its predecessor is divisible by 5, and $(1+\sqrt2)^5=41+29\sqrt2$. Thus prime support alone can give exact index 3 or 5. The recurrence and finite tests in the linked certificates include both examples.

## What this gives for the height

For $U=13x$ the regulator is exactly $R_D=\operatorname{arsinh}(13x)=\log(26x)+O(x^{-2})$. Thus a pointwise inequality $D\gg x^s$ for some $s>1/2$ is equivalent to $R_D\le(2-\kappa)\log D+O(1)$ for some $0<\kappa<2$. Dirichlet's formula in terms of the ordinary class number and the primitive real character of discriminant $4D$ gives
$$
h_K R_D=\sqrt D\,L(1,\chi_{4D}).
$$
Equivalently the remaining estimate asks for $h_K\ge\sqrt D L(1,\chi_{4D})/((2-\kappa)\log D+O(1))$ on this family. Bounded character sums over complete periods give $L(1,\chi_{4D})\ll\log(2D)$ by summing to $4D$ and partial summation on the tail. Using $h_K\ge1$ yields $R_D\ll\sqrt D\log(2D)$, hence $D\gg(\log(2U)/\log\log(3U))^2$. This unconditional bound is weaker than the strict benchmark power. [Bradley–Özlük–Snyder, p. 267, before Corollary 1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/0281428A50D346C43649541C8232ADC3/S000497270002030Xa.pdf#page=9) · [Equivalent modular-degree threshold](09-quartic-twist-and-bennett-skinner-frey.md)


On the benchmark, $\operatorname{disc}K=8d$ has $1+\omega(d)$ distinct prime divisors. The norm-minus-one unit identifies ordinary and narrow class numbers. Gauss's genus theorem gives $2^{\omega(d)}\mid h_K$, so the preceding upper estimate sharpens to $R_D\ll 2^{-\omega(d)}\sqrt D\log(2D)$. [Note 00](00-effective-abc.md) gives a power lower bound for $D$ directly from effective abc. [Genus theorem, Wood, Theorem 2.2.1](https://people.math.harvard.edu/~mmwood/Publications/PCMIWood.pdf#page=16)
