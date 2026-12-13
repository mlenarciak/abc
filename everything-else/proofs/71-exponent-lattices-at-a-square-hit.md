# Exponent lattices at a benchmark square hit

Put $U=13\cdot29^b$ for $b=227+256j$, $K=(U^2+1)/2$, and $R=(U+1)/(U-1)$. The integer $K$ is coprime to 6. The reduced numerator and denominator of $R$ are consecutive integers greater than one, both coprime to $13\cdot29K$. Thus $13,29,R$ are multiplicatively independent. Both $U$ and $R$ have fourth power one modulo $K$.

## The fourth power modulo the cofactor

 There is an explicit residue $\beta\bmod K^3$ such that for every $d\mid K^3$ and every $r,t\in\mathbf Z$,
$$
 (U^rR^t)^4\equiv1\pmod{Kd}\quad\Longleftrightarrow\quad r+\beta t\equiv0\pmod d,
 \qquad \beta=\frac{K-1}{U}+\frac{2K^2}{3U}\pmod{K^3}.
$$
In particular $\beta\equiv U\pmod K$. At a size-qualified $p$ with $K=sp^2$, $0<s<p$, this gives the canonical digit
$$
 (U^rR^t)^{p-1}\equiv1+s(r+Ut)p^2\pmod{p^3}.
$$
Indeed $(U^rR^t)^4\equiv1-4K(r+Ut)\pmod{K^2}$ and $4\mid p-1$. This applies in both Fermat-quotient branches at 29.

For the full precision use $X=U^4=(1-2K)^2$ and $Y=R^4=((1+K/U)/(1-K/U))^2$. The polynomial $L(1+z)=z-z^2/2+z^3/3$ is additive on products of units $1+Kz'$ modulo $K^4$ by direct expansion. The quotient $L(1+z)/z$ is a unit at every prime of $K$. Dividing by $K$ gives
$$
 \frac{L(X)}K=-4-4K-\frac{16}{3}K^2,\qquad
 \frac{L(Y)}K=\frac4U+\frac{4K^2}{3U^3}\pmod{K^3}.
$$
The first residue is invertible modulo $K^3$. Their quotient $L(Y)/L(X)$ equals the stated $\beta$, using $U^2\equiv-1\pmod K$. Moreover
$$
                         \beta^2+1\equiv K^2/3\pmod{K^3},
$$
since $((K-1)/U)^2+1=K^2/U^2$. These computations prove the lift criterion and its sharp Gaussian range.

## Exact shortest vectors and a divisor sum

 For $d\mid K^2$, the pairs satisfying the lift form the ideal $\ker(\mathbf Z[i]\to\mathbf Z/d,\ i\mapsto\beta)$. Its index is $d$ and a generator has norm $d$, since $\mathbf Z[i]$ is Euclidean. The shortest nonzero exponent vector has Euclidean length exactly $\sqrt d$. All pairs are a rotation and scaling of the integer square lattice. For $d\mid K^3$ with $d\nmid K^2$, the kernel fails closure under a quarter turn, since rotating $(-\beta,1)$ would require $d\mid1+\beta^2$. Thus the Gaussian conclusion reaches local precision $p^6$ at a square of exact valuation two and stops at the next power. For $d=K,K^2$, respective ideal generators are $(U-i)/(1+i)$ and its square $-U+(1-K)i$.

Write $(U^rR^t)^4=J/L$ in reduced form, and let $r_2(N)$ count ordered signed representations as two squares. For every $N\ge1$,
$$
 \sum_{r^2+t^2=N}\gcd\left(K^2,\frac{J-L}{K}\right)
 =\sum_{d\mid\gcd(K^2,N)}\varphi(d)r_2(N/d).
$$
Here $K\mid J-L$ and the denominator $L$ is coprime to $K$. Expand each gcd as a sum of $\varphi(d)$. The shell of norm $N$ in an ideal with generator of norm $d$ has $r_2(N/d)$ points if $d\mid N$ and zero otherwise. This identity gives a precise limitation on probing the exceptional square with these monomials. A shell can record the extra lift at $p$ only when $p\mid N$. For any cofactor prime $q$, detecting the next lift at both $p$ and $q$ requires length at least $\sqrt{pq}$, with equality attained. Neither conclusion assumes independence of the prime factors.

## Primes in the two neighbors

 Put $a=v_2(U-1)$, $A_+=(U+1)/2$ and $A_-=(U-1)/2^a$. These odd parts have disjoint support, also disjoint from $13\cdot29K$. At a size-qualified prime, at least one of their actual prime divisors has order divisible by $p$ modulo $p^3$. If $q_p(2)=(2^{p-1}-1)/p\bmod p$ is nonzero, each side has such a divisor already modulo $p^2$.

Indeed $(U+1)^2=2U(1+sp^2/U)$ and $(U-1)^2=-2U(1-sp^2/U)$. Additivity of the Fermat quotient gives $2q_p(A_+)=-q_p(2)$ and $2q_p(A_-)=(1-2a)q_p(2)$. Here $a<6b$ and $p\ge29^{3b/4}>8^b>72b^2$, so both coefficients are nonzero. If $q_p(2)=0$, both odd parts also lift modulo $p^2$. With $h=(2^{p-1}-1)/p^2\bmod p$ and $D_\pm=(A_\pm^{p-1}-1)/p^2\bmod p$, the same identities give
$$
 2D_+=s-h-s/U,\qquad 2D_-=s+(1-2a)h+s/U\pmod p.
$$
If both vanish, elimination forces $(a-1)U\equiv a\pmod p$, hence $p\mid a^2+(a-1)^2$, excluded by the size bound. A nonzero digit on a complete odd part forces an actual prime divisor with the stated order, by multiplication. This gives arithmetic information about the neighboring values on every putative first hit. The witness prime may vary with the row.

## The original bases at 483

 The actual $K$ has $v_5(K)=2$ and $v_{6,358,997}(K)=1$. At $d=6,358,997$, $(-2506,281)$ is a shortest lifting vector. Squaring its Gaussian integer gives $(6,201,075,-1,408,372)$ at $d=(6,358,997)^2$. At the first excluded 5-adic level $d=5^5$, $\beta\equiv807\pmod{3125}$. The pair $(2318,1)$ gives fourth-power valuation seven at 5, while its quarter turn $(-1,2318)$ gives valuation six. These use the original bases and actual integer. For a hypothetical size-qualified prime at 483, $a=10$, so simultaneous vanishing of the two neighboring digits would require $p\mid181$. The two digit identities also give a concrete witness at the known square prime 5. The odd part $(U-1)/1024$ is $19\bmod25$ and has no prime divisor through $100{,}000$. Thus it has a prime above $100{,}000$ whose residue is a non-fifth-power modulo 25. The unknown large square at 483 remains open. [Integer and shell replay](../scripts/benchmark_lift_lattices.py)

## The next lattice in a weighted norm

For $d\mid K$, every vector of $L_{K^2d}$ can be written uniquely as $w=\eta(x+iy)$. Its extra condition is exactly $x+2Uy\equiv0\pmod d$. Indeed the two coefficients of $r+\beta t$ after this substitution are
$$
 U+(K-1)\beta=\frac{K^2(1+2K)}{3U},\qquad U\beta-(K-1)=\frac{2K^2}{3}.
$$
Multiplication by $3U$ and cancellation of $K^2$ give the assertion. This establishes the direction of the lift at every divisor $d$, including composite divisors.

Map $(x,y)$ to $x+2iy$. The eligible points are exactly $\gamma_d\mathbf Z[2i]$, where $\gamma_d=A+2Bi$ is the generator of $\ker(\mathbf Z[i]\to\mathbf Z/d,i\mapsto U)$ oriented to have even imaginary coordinate. Indeed $N\gamma_d=d$ is odd, so $A$ is odd. Multiplication by $\gamma_d$ preserves the parity of the imaginary coordinate of every Gaussian integer. The entire residual lattice therefore has parametrization
$$
 x=Am-4Bn,\qquad y=Bm+An,\qquad x^2+4y^2=d(m^2+4n^2).
$$
Its least nonzero weighted norm is $d$. In ordinary Euclidean length every nonzero $w\in L_{K^2d}$ satisfies $|w|\ge K\sqrt d/2$.

This also gives an exact divisor sum. Write $(U^rR^t)^4=J/L$ in reduced form for $r+it=\eta(x+iy)$, and let $r_{1,4}(N)$ count all ordered signed representations as $x^2+4y^2=N$. For every $N\ge1$,
$$
 \sum_{x^2+4y^2=N}\gcd\left(K,\frac{J-L}{K^3}\right)
 =\sum_{d\mid\gcd(K,N)}\varphi(d)r_{1,4}(N/d).
$$
Indeed $K^3\mid J-L$ and the new lift at $d$ is exactly the weighted-norm lattice above. Sum $\varphi(d)$ over its divisibility conditions. The Gaussian shell identity stops at $K^3$ precision in the modulus, and the changed norm describes the ensuing full stage through $K^4$.


## The local return modulo the fourteenth power

Suppose $K=sp^2$ on the benchmark with $0<s<p$, and let $w=r+it\ne0$. At every qualifying $p$,
\[
 (U^rR^t)^4\equiv1\pmod {p^{14}}
 \quad\Longrightarrow\quad
 \sqrt{r^2+t^2}\ge \frac{p^6}{2s}\ge\frac{p^{16/3}}{170}.
\]
This estimate concerns the **same prime on a single row**. The nonconstant $s$ is the actual half-cofactor. The second inequality follows from $s\le 85p^{2/3}$ in [Note 68](68-odd-valuation-primes-on-the-unrestricted-rows.md#two-base-p-digits-at-any-size-qualified-hit).

Write $\iota\in\mathbf Z_p$ for the square root of $-1$ congruent to $U\bmod p^2$ and set $z=\log(U/\iota)=\tfrac12\log(1-2K)$. Thus $v_p(z)=2$. A qualifying $p$ exceeds 7. The local logarithms on $1+p\mathbf Z_p$ preserve valuations, as follows directly from their power series. Write $\beta_p=\log(R^4)/\log(U^4)$. A return modulo $p^{2+e}$ is exactly $r+\beta_p t=0\bmod p^e$. The rational residue $\beta$ above is the truncation used at those lower precisions.

With $U=\iota e^z$, logarithmic differentiation gives
\[
 \frac{d}{dz}\log(R/R(0))=-\frac{2U}{U^2-1}=\frac{\iota}{\cosh z}.
\]
Here $R(0)=-\iota$. Since $\log(U^4)=4z$, the exact slope is $\beta_p=\iota f(z)$ with
\[
 f(z)=\frac1z\int_0^z\frac{dv}{\cosh v}
 =1-\frac{z^2}6+\frac{z^4}{24}-\frac{61z^6}{5040}+\cdots.
\]
The integral denotes termwise integration of the convergent series. After multiplying exponent vectors by $\eta=U+(K-1)i$, their slope becomes
\[
 \lambda=\frac{U\beta_p-(K-1)}{U+(K-1)\beta_p}
 =\iota\frac{\cosh z-f(z)}{\cosh z\,f(z)-1}.
\]
In this identity $K-1=-e^z\cosh z$. The two series in the quotient have leading terms $2z^2/3$ and $z^2/3$. Both coefficients of $z^4$ vanish. The coefficients of $z^6$ are $17/1260$ and $1/315$ respectively. In particular
\[
 v_p(U+(K-1)\beta_p)=4,\qquad
 v_p(\lambda-2\iota)=8.
\]
Indeed the difference between the numerator and twice the denominator has first term $z^6/140$. In each series the coefficient of degree $n$ has denominator dividing $(n+1)!$. This follows by inverting the exponential generating function for $\cosh$ with integral constant term 1, termwise integrating, and multiplying exponential generating functions. For even $n\ge8$ and $p\ge11$, each term has valuation at least $2n-(n+1)/10>12$. Hence the two leading valuations survive the tails. In particular the weighted direction persists for eight residual powers of $p$ and fails at the ninth.

For the length estimate choose the Gaussian prime $\pi$ above $p$ in the orientation $i\mapsto\iota$. Write $\eta=\pi^4\eta_s$ with $N\eta_s=s^2$. The orientation follows from $\eta=-((U-i)/(1+i))^2$, $v_p(K)=2$, and the fact that the conjugates of $U-i$ are coprime at $p$. At a return modulo $p^{6+j}$, $0\le j\le8$, reduction to the first four exponent layers gives $w=\pi^4 v$. Indeed $\beta_p\equiv\iota\bmod p^4$ by the series for $f$. Write
\[
   s^2 w=\eta(x+iy),\qquad x+iy=\overline{\eta_s}v\in\mathbf Z[i].
\]
The cofactor $s$ is a unit at $p$. Removing the coefficient of valuation four gives $x+\lambda y=0\bmod p^j$. Since $\lambda\equiv2\iota\bmod p^j$, it follows that $p^j\mid x^2+4y^2$. This is a positive integer, and $x^2+4y^2\le4(x^2+y^2)$. Taking absolute values in the displayed Gaussian identity yields
\[
 |w|\ge\frac{p^{2+j/2}}{2s}.
\]
The choices $j=2$ and $j=8$ give the bounds at $p^8$ and $p^{14}$ respectively. Beyond $j=8$ the equality $v_p(\lambda^2+4)=8$ prevents the same weighted ideal description.

The control $U=117$, $p=37$, $s=5$ has $(\lambda/\iota-2)/p^8=20\bmod37$. The squared length of its shortest $p^{14}$ return is $3{,}719{,}977{,}253{,}831{,}368{,}253$. The script obtains the slope by direct modular logarithms, finds the shortest vector by integer lattice reduction in dimension two, tests the return by modular exponentiation, and exhibits failure of the weighted direction at the next power. On the benchmark row $b=588{,}771$, the prime 137 has valuation two in $K$ and is below the required size. Its corresponding digit is $136\bmod137$, and its shortest return at $137^{14}$ has squared length $9{,}781{,}447{,}300{,}042{,}621{,}098{,}247{,}553$. The script also checks the large-prime control $p=801{,}037$ and the actual prime 5 at exponent 483, where the residual valuation is seven. The large-prime controls have their indicated $U$ and do not assert a size-qualified occurrence on the benchmark sequence. [Independent modular checks](../scripts/benchmark_weighted_lifts.py)

Lean proves the neighboring fourth-power identity, the norm divisibility, the exact quarter-turn criterion, the truncated-slope defect, the cancellation after Gaussian multiplication, and the two sixth-order polynomial identities used to compute the new slope. The logarithm estimates and the fourteenth-power bound above are written proofs. Benchmark finiteness would require further input forcing a sufficiently short return at a qualifying prime, or otherwise controlling which primes give the original square. [Lean theorems](../lean/BenchmarkSquareHit.lean)

## Counting products of both fixed bases

For any size-qualified hit at $b$, put $m=\operatorname{ord}_p(29^4)$. Inside $\mathbf F_p^\times$, the group generated by 13 and 29 has order $4m$, since it is also generated by $U$ (of order four) and 29. The lattice of exponent pairs whose product is $\pm1\bmod p$ therefore has index $2m$.

In coordinates $X=a\log13$, $Y=d\log29$, consider the open hexagon $\max(|X|,|Y|,|X+Y|)<\log p$. For a point in it, both the numerator and denominator of the reduced fraction $13^a29^d$ are positive odd integers below $p$. Their sum is positive, even and below $2p$, so cannot be divisible by $p$. Their difference has absolute value less than $p$. Thus the only lattice point in the hexagon is the origin, by unique factorization. The hexagon has area $3(\log p)^2$ and the lattice determinant is $2m\log13\log29$. Minkowski's convex body theorem gives

$$
 m\ \ge\ \frac{3(\log p)^2}{8\log13\log29}.
$$

There is an exact count avoiding logarithms. Write $n/k=13^a29^d$ in lowest terms, now with arbitrary signed exponents. The pairs with $\max(n,k)^8<29^{3b}$ belong to the half-sized hexagon. Any two distinct such pairs occupy different classes modulo the index-$2m$ lattice because their difference lies in the full open hexagon. At $b=227,483,739$ the counts are $28{,}577$, $129{,}281$, and $302{,}561$. Conditional on a qualifying hit on the indicated row, the order $m$ is therefore at least **14,289**, **64,641**, or **151,281**. This bound holds on either Fermat-quotient branch. [Signed lattice count](../scripts/benchmark_paired_returns.py)

On the regular branch $29^{p-1}\not\equiv1\pmod{p^2}$, $29^4$ has order $pm$ modulo $p^2$. If $V=13^u29^v$ with $u,v\ge0$, $v\ne bu$, and $V^4\equiv1\pmod{p^2}$, then $pm\mid v-bu$, since $U^4\equiv1\pmod{p^2}$. Either $v\ge pm$ or $u\ge pm/b$. With $p^4\ge29^{3b}$, it follows that

$$
 \log V\ \ge\ \frac{pm\log13}{b}\ \ge\ \frac{27\log29}{128}\,pb.
$$

This also applies to every return modulo $p^2D$ for $D\mid s$. An upper bound forcing an independent return of smaller height on the actual sequence would exclude this branch. The existence of such a return and the branch $29^{p-1}\equiv1\pmod{p^2}$ remain open. [Exact counts and cofactor controls](../scripts/benchmark_paired_returns.py)

## Simultaneous digits at the moving prime and at 5

Let $p=20{,}976{,}502{,}479{,}253$ and take the prime base $a=9{,}273{,}413{,}118{,}746{,}149$. For $u=13a$ one has $u^2+1=2sp^2$ with $s=5\cdot137\cdot24109<p$ and $a^3<p^4$. Exponent one is the first ordinary hit for this modified base, since exponent zero gives 170. The shortest nonzero fourth-power return for $u,(u+1)/(u-1)$ modulo $p^{14}$ has squared length greater than $1.009p^{12}$. The integer verifier computes a basis of the full return lattice, Gauss-reduces it and checks the basis by direct modular exponentiation.

On the original base 29, traces $U_j=13\cdot29^{227+256j}$ can match $-u$ modulo any $p^k$ and $+u$ modulo any $5^h$ simultaneously. Indeed the order of $29^{256}$ modulo $p$ is $o=5{,}244{,}125{,}619{,}813$, coprime to 5, and the first matching index is $1{,}049{,}219{,}522{,}053$. The step $29^{256o}$ is nonidentity modulo $p^2$. Each extra digit at $p$ therefore fixes one more digit of $j$, giving a class modulo $op^{k-1}$. At 5 the step $29^{256}\equiv21\pmod{25}$ likewise gives one class modulo $5^{h-1}$. The Chinese remainder theorem joins them. For $k\ge3$ the actual cofactor $(U_j^2+1)/(2p^2)$ then agrees with $s$ modulo $p^{k-2}$ and $5^h$. For $k\ge14$ sign change at $p$ reflects one coordinate of the return lattice and preserves its lengths. Every such original row misses the size requirement for this $p$. The small total cofactor, size cutoff and first ordinary hit occur together on the modified base. The verifier checks three further examples, including two reproducing the exact $5^2$ direction of exponent 483 modulo 125. [Prime certificates, CRT lifts and reduced bases](../scripts/benchmark_paired_returns.py)
