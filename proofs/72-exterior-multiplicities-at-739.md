# Gaussian orientation and exterior multiplicities at the signed 739 trace

Let $T=26\cdot29^{739}$, $U=T/2$ and $N=U^2+1$. Suppose the signed period-nine word has trace $T$ at integers $A\ne0,R$, with $F=1+AR$, $2t=AF^4+R$, $m=t^2+F^4$, and Pell denominator $P$ so $N=mP^2$. The period-nine trace test modulo four forces both coordinates even. Write $V=|F|$, $g=13^{v_{13}(F)}29^{v_{29}(F)}$, and $W=V/g$.

Every such row satisfies

$$
 W\ge 21687025977707186036145351122612416606533109,\qquad
 \frac{W}{\gcd(W,P)}>10^6,\qquad \frac{W^4}{\gcd(W^4,P)}>10^{65}.
$$

Thus there is a prime $q\notin\{2,13,29\}$ splitting in $\mathbf Q(\sqrt N)$ with $2v_q(F)>v_q(N)$. The product of $q^{v_q(F)-v_q(N)/2}$ over all such primes exceeds a million. Here $v_q(N)=2v_q(P)$ at every prime of $F$, since $q\nmid m$. If the exterior part $W$ is squarefree, the product of its primes outside $N$ exceeds a million. In addition $v_{13}(F)\le15$, with $v_{13}(F)\le14$ if $29\mid F$. These are effective single-index bounds with composite $P$ allowed.

On the negative-$F$ branch at least one exterior prime $q\equiv3\pmod4$ has odd valuation, and this prime necessarily misses $N$. Indeed $F\equiv1\pmod4$ implies $|F|\equiv3\pmod4$, and $N=U^2+1$ has no prime divisor $3\bmod4$. On the positive branch the multiplicity excess permits a prime already appearing to a smaller exponent in $P$.

### Exact Gaussian divisor and the two real branches

Let $(x,y)$ be the top row of the signed four-digit matrix $H$, as in Note 63. Direct multiplication gives

$$
 x=(1+A^2F^3)^2+A^2F^2,\quad y=A(1+F+A^2F^4),\quad
 H=\begin{pmatrix}x&y\\F^2y&1+A^2F^4\end{pmatrix}.
$$

The equations $F^2 x-(1+A^2F^4)=2ty$ and $\det H=1$ give $F^2(x^2-y^2)-2txy=1$. The signed trace equation gives $U=t(x^2+y^2)+F^2xy+(1+A^2F^4)y=t(x^2-y^2)+2F^2xy$. Hence

$$
 U+i=(t+iF^2)(x-iy)^2,\qquad UF^2-t=2mxy,\qquad Ut+F^2=m(x^2-y^2).
$$

In particular the divisor $t+iF^2$ has one fixed orientation at every odd prime of the unknown cofactor $m$. It is a Gaussian greatest common divisor of $m$ and $U+i$, up to associates. To see the reverse divisibility, $\gcd(t,F)=1$, while an odd prime dividing both conjugates of $t+iF^2$ would divide both $2t$ and $2F^2$. Likewise the two conjugates of $U+i$ have no common odd Gaussian prime. The factor at $1+i$ has exponent one because $U$ is odd and $U^2+1\equiv2\pmod8$. Thus a proposed $P$ determines the possible square coordinate $F^2$ by one Gaussian Euclidean algorithm. If both coordinates could be squares, each associate can be checked directly. This refines the linear Gaussian divisor in Note 69.

The case $R=0$ gives the trace of nine copies of the digit $A$. Its positive quadratic unit is a ninth power, excluded by [Note 12's benchmark fundamental-unit theorem](12-supported-pell-units.md). For $A\ne0$, $R\ne0$, simultaneous sign reversal negates $T$. To verify the actual unit ordering, assume $A>0$ first, put $u=AF^2$, and let $z>0$ solve $z^2-(u+(F-1)/u)z-1=0$. Then

$$
 (z-u)(z+1/u)=Fz/u,\quad |z-u|<V/u,\quad
 \eta=(1+uz)^2/F,\quad \epsilon=z\eta^2.
$$

For $A\ge2$ and $|R|\ge2$ one has $V\ge3$, $u\ge2V^2$, $z>1$ and $|\eta|>1$. Thus $1<|\eta|<\epsilon$ on both real branches, where the trace is $T=\epsilon-1/\epsilon>0$. This also proves that an even nonaxial row with positive target must have $A>0$. On an integral row, for every prime $q\mid F$ one has $q$ odd and $4m\equiv R^2\not\equiv0\pmod q$. Thus $q$ is unramified and splits in $\mathbf Q(\sqrt m)=\mathbf Q(\sqrt N)$, even if $q\mid P$. This is Note 63's integral splitting condition.

### A finite root calculation at 13 and 29

One has $107/108<z/u<109/108$ and $(1+uz)/u^2<82/81$ by the bounds just given. Therefore $V^{16}<2T$ and $T<2A^9 V^{16}<27 V^{25}/|R|^9$. For instance $\epsilon/(A^9 V^{16})$ lies between $(107/108)^5$ and $(109/108)(82/81)^4$, and $A\le(V+1)/|R|\le4V/(3|R|)$.

[Note 69](69-reciprocity-on-the-trace-words.md) gives $j=v_{29}(F)\le1$ on both signed branches. Note 63 gives $R^2-TR-1\equiv0\pmod{g^4}$. At $13,29$ its roots $\pm1$ modulo the prime are simple. For every $g=13^e29^j$ with $g^{16}<2T$ lift the two roots at each prime and combine by CRT. Let $r_g$ be the least absolute nonzero even representative among all these classes. Then

$$
 2r_g\le\lfloor(2T)^{1/16}\rfloor+1,\qquad
 W>\left(\frac{T r_g^9}{27g^{25}}\right)^{1/25}.
$$

The first test leaves 31 of 121 pairs $(e,j)$, with the exponent cutoffs above. The smallest integer lower bound from the second is the displayed value for $W$, attained in this calculation at $g=1$. [Note 67's second shifted congruence](67-alternating-power-pell-words.md) implies $\gcd(W^4,P)=\gcd(W^4,R^2+1)$. Since $R^2+1<V^2$, one has $W^4/\gcd(W^4,P)>W^2/g^2$. The 31 lower bounds give $W^2/g^2>10^{65}$ throughout.

### Testing excess above the Pell multiplicity

Modulo $F$, $P\equiv1+A^2$, so $\gcd(W,P)=\gcd(F,A-R)$ by $A^2+1=A(A-R)+F$ and $\gcd(P,13\cdot29)=1$. On the diagonal $A=R$ one has $A\mid T$ and $T\equiv10A\pmod{A^2}$ by the displayed formulas for $H$. If $29\mid A$, then $29^{739}\mid A$, contradicting $V^{16}<2T$. Otherwise parity leaves $A=2,26$, both excluded by their traces modulo 29. Thus $A\ne R$.

If $W/\gcd(W,P)\le L$, then $A|R|-1\le V\le gL|A-R|\le gL(A+|R|)$. Consequently $\min(A,|R|)\le2gL$. For $L=10^6$ the 31 pairs already listed suffice. Small $R$ runs over its lifted classes modulo $g^4$, with either sign. Small $A$ runs over $A\equiv T-R\pmod g$, since $AR\equiv-1\pmod g$ and $R^2-TR-1\equiv0\pmod g$. Both coordinates are even. Intersect each progression with the one-coordinate projections of the actual trace modulo the odd primes below 150. Deduplicating leaves 193 values of $A$ across the two signs and one signed value of $R$.

For each survivor the direct digit multiplication brackets $T$ strictly between consecutive traces as the remaining even magnitude increases, or below its first value. On the positive branch the digits and center are nondecreasing in each magnitude, with the center strictly increasing, and the Gram top-left entry is positive. On the negative branch set $v=|R|$ and $f=Av-1\ge3$. The [six-digit conversion](65-the-positive-period-thirteen-word.md) gives the positive digits $(A-1,1,Af^3-1,Af-1,1,Af^2-1)$. Each is nondecreasing in either magnitude. The center $s=Af^4-v$ is positive. At fixed $v$ it strictly increases with $A$, and at fixed $A$ its derivative in $v$ is $4A^2 f^3-1>0$. Thus $sP+2D$ strictly increases and tends to infinity on both branches. This proves the claimed finite exclusion. The [standard-library replay](../scripts/benchmark_739_exterior.py) also checks the Gaussian identities and both gcd identities on 450 nonaxial signed words.

Note 63 establishes splitting on integral rows and asymptotic exterior mass with ineffective thresholds. The bounds above specify a single target, include both signs, and compare the exponents in $F$ to those in its own unknown Pell denominator. They leave the existence of an integral row open.

### The cofactor after square removal at exponent 739

Every integer decomposition $N=mP^2$ satisfies

$$
 m\ge610(3\cdot10^{18}+17)=1{,}830{,}000{,}000{,}000{,}000{,}010{,}370>1.83\cdot10^{21}.
$$

Put $C=N/610$ and write $C=dv^2$ with $d$ squarefree. Direct division gives $C\equiv401\pmod{610}$ and $C\equiv17\pmod{24}$. Thus $\gcd(C,610)=1$, and $C\equiv2\pmod3$ already excludes $m=610$. Since $v$ is coprime to 6, $v^2\equiv1\pmod{24}$ and $d\equiv17\pmod{24}$. In particular some prime $q\mid d$ is $2\bmod3$. Every odd prime of $N=U^2+1$ is $1\bmod4$, so this new odd-valuation prime is $5\bmod12$. Direct division excludes all integers in this class from 5 through $1{,}000{,}036$ as divisors of $C$, giving $q\ge1{,}000{,}037$.

The kernel $d$ is $1\bmod8$. For each of the 69 odd primes $\ell\le349$ the integer $C$ is coprime to $\ell$, so $d$ lies in $C(\mathbf F_\ell^\times)^2$. The Chinese remainder sieve used at exponent 483 takes the initial class $C\bmod8$ and gives the following counts on three disjoint intervals. A planted kernel of 1009 checks the $1\bmod8$ class against direct enumeration. [Chinese remainder sieve](70-the-exact-squarefree-kernel-at-483.md) · [Exponent-739 replay](../scripts/benchmark_739_kernel.py)

| Interval for $d$ | Through 53 | Through 89 | Through 107 | Through 349 |
|---|---:|---:|---:|---:|
| $[1,10^{17}]$ | 103826150689 | 362307068 | 21766958 | 0 |
| $(10^{17},10^{18}]$ | 934435475110 | 3260767932 | 195931706 | 0 |
| $(10^{18},3\cdot10^{18}]$ | 2076523404602 | 7246200309 | 435392763 | 0 |

It follows that $d>3\cdot10^{18}$. The endpoint is divisible by 24, so $d\ge3\cdot10^{18}+17$. Since 610 is squarefree and coprime to $d$, the squarefree part of $N$ is $610d$. Each square removal leaves $m=610d w^2$ for a positive integer $w$, which gives the claimed bound.

For a size-qualified $p$ on this row, $p^4\ge29^{3\cdot739}$ and $p^2\mid N$. Since $p$ divides the square part of $C$, the large-kernel bound gives $p\le\lfloor\sqrt{C/(3\cdot10^{18}+17)}\rfloor$. The lower and upper endpoints have 811 and 1,072 digits, respectively. The residue $m\equiv2\pmod3$ after square removal actually holds at every exponent, since neither $13\cdot29^b$ nor a denominator $P$ with $P^2\mid N$ is divisible by 3. [Lean transfer for all exponents](../lean/BenchmarkSquareHit.lean)
