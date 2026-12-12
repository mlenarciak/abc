# The squarefree part of the first period-nine digit

Take the two-parameter period-nine family with positive even integers $A,R$, $F=1+AR$ and half-word $(A,AF^3,AF,AF^2)$. Let $H$ be the product, in that order, of the matrices $\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$ for those four digits. Write $P=(HH^\mathsf T)_{11}$, $D=(HH^\mathsf T)_{12}$ and $T=(AF^4+R)P+2D$. The benchmark requires $T=26\cdot29^{227+256j}$, $j\ge0$. This family admits prime denominators and passes every fixed trace modulus. [Construction and local controls](61-two-varying-pell-digits.md#three-growing-digits-with-an-unrestricted-trace)

**For each positive squarefree integer $d$, only finitely many exact-trace pairs in this family have $A=dh^2$. The class $d=754$ has no such pair at any index. For $0\le j\le255$, every exact-trace pair has $d>10{,}000$.** The parameters $R$, the Pell denominator and all primes of the cofactor are unrestricted in these statements. The proof also gives an effective separation between some indices with the same $d$, uniformly in $d$.

## The integer between two consecutive squares

Put $u=1+A^2F^3$ and $v=1+A^2F^4$. Multiplying the four digit matrices gives

$$
H=\begin{pmatrix}u^2+A^2F^2&A(Fu+1)\\vAF^2+AF^3&v\end{pmatrix}.
$$

After substituting $R=(F-1)/A$, the three highest powers of $A$ in $T/A$ can be matched by the square of a polynomial in $A,F$ with denominator eight. Its numerator $B$ and the residual polynomial $E$ are

$$
\begin{aligned}
B&=8A^4F^8+4A^2F^4(5F+4)+15F^2+4F+8,\\
E&=8A^4F^6(5F-8)+A^2F^2(95F^2-56F-192)+64(F-1).
\end{aligned}
$$

Direct multiplication gives

$$
64AT=(AB)^2+E,\qquad 0<E<40A^4F^7.
$$

For the upper bound, the term $-64A^4F^6$ absorbs $95A^2F^4+64F$. Each summand in the displayed expression for $E$ is positive. Since $B\ge8A^4F^8$, the strict inequalities imply both

$$
(AB)^2<64AT<(AB+1)^2,\qquad
0<8\sqrt{T/A}-B<\frac{5}{2A^2F}.
\tag{1}
$$

The second bound follows by factoring the difference of the squares and using $8\sqrt{T/A}+B>2B$. In particular $AT$ is never a square. For any odd $b=2k+1$, an exact trace equals $754q^2$ with $q=29^k$. This excludes $A=754h^2$ for every $h$. Yet for every fixed modulus $M$ one can take $A=754(2M)^2$ and choose positive even $R\equiv26\cdot29^b\bmod M$. At $A=0$ the two polynomials specialize to $P=1,T=R$, so this excluded class passes the fixed-modulus test too. [Kernel-checked square gap and signed error](../lean/PellTraceSquareClass.lean)

Changing the four digits can reverse this conclusion. The half-word $(2,4,2,2)$, followed by its reverse and $2t$ with $t=324187398$, gives $P=2801$ prime and $U=952916^2$. Thus $AT=4U$ is a square. The cofactor $m=105097469313211937$ is squarefree and $U+P\sqrt m$ is the fundamental negative unit in the maximal order. This example misses the benchmark size cutoff $13^3P^4\ge U^3$. It shows where the specified digit pattern enters the square-gap argument. [Matrix, factor and fundamental-unit checks](../scripts/benchmark_digit_curves.gp)

## Finiteness for each squarefree part

The height comparison used below is

$$
A^9F^{16}\le T\le100 A^9F^{16}.
\tag{2}
$$

For a direct check, expanding $T/A$ using $R=(F-1)/A$ gives, in descending powers of $A$,

$$
\begin{aligned}
T/A={}& A^8F^{16}+A^6F^{12}(5F+4)+A^4F^8(10F^2+11F+6)\\
 &+A^2F^4(10F^3+9F^2+7F+4)
   +5F^4+F^3+F^2+F+1+(F-1)/A^2 .
\end{aligned}
$$

Every summand is nonnegative. Replacing $F-1$ with $F$ and bounding each monomial by the leading monomial times its coefficient proves (2).

Write $A=dh^2$, put $\alpha_d=8\sqrt{754/d}$ and $z=hB$. Equations (1) and (2) give

$$
0<\alpha_d q-z < \frac{5}{2\sqrt d\,A^{3/2}F}
                  \le \frac{5}{2\sqrt d}\,q^{-1/8}.
\tag{3}
$$

Indeed $q\le A^{9/2}F^8$ and $A^{9/16}\le A^{3/2}$. The first upper bound in (3) is already below one for $A\ge2,F\ge5$. Thus $z=\lfloor\alpha_d q\rfloor$.

For each fixed squarefree $d\ne754$, $\alpha_d$ is quadratic irrational. Dividing (3) by $q$ gives an error $O(q^{-1-1/8})$. Once the fraction $z/q$ is reduced its denominator is still a power of 29 and is at most $q$. For large $q$ the error is less than the reduced denominator to the power $-1-1/16$. Ridout's theorem gives only finitely many such rational numbers. A fixed rational number has positive distance from $\alpha_d$, so it can occur for only finitely many $q$. Bound (2) leaves finitely many $A,R$ at each $q$. The argument gives no effective last index for general $d$. [Ridout, Mathematika 4 (1957), pp. 125–131](https://www.cambridge.org/core/journals/mathematika/article/abs/rational-approximations-to-algebraic-numbers/9B22B10EFDE4FFC405FCAAFB12C67D3C) · [Restricted-denominator corollary immediately before Theorem 2, p. 2](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/HRI2011.pdf#page=2)

Consequently any infinite sequence of distinct exact-trace pairs must eventually have a prime outside each prescribed finite set occurring to odd valuation in $A$. Enlarge that set to contain $2,13,29$. Such a prime divides none of $R,F,P$ because $F\equiv P\equiv1\bmod A$ and $T\equiv R\bmod A$. This locates a moving prime in the first digit. It leaves open whether the cofactor admits the exceptional square divisor.

## Two indices with the same squarefree part

Let $k_2=k_1+t$, $t>0$. Suppose there are exact-trace pairs at both indices with the same $d$. Then

$$
  8(t+1)\le k_1\quad\Longrightarrow\quad
  v_{29}(h_2)=v_{29}(h_1)+t,\qquad 72t\le k_1+6 .
\tag{4}
$$

In fact, (3) gives $0<\alpha_d q_2-29^t z_1<(5/2)29^{t-k_1/8}<1$ under the indicated hypothesis. Taking integer parts yields $z_2=29^t z_1$. Among all 841 pairs $(A,R)\bmod29$, exactly 29 give $T=0$, and $B$ is a unit at every one of them. Thus $v_{29}(z_i)=v_{29}(h_i)$ and the first assertion follows. [Lean finite residue theorem](../lean/PellTraceSquareClass.lean) · [Independent count](../scripts/benchmark_digit_curves.gp)

For the size bound set $s=v_{29}(A_2)\ge2t$, $g=29^s$ and abbreviate $A=A_2,R=R_2$. By (2), $T\ge A^{25}R^{16}\ge g^{25}$. Since $T=26\cdot29^b$ and $26<29$, we have $b\ge25s$. In particular $g^3\mid T$. Also $T\equiv R\bmod A$, so $g\mid R$. The polynomial $T-R-9A$ has integer coefficients and all its monomials have total degree at least three. This follows by reducing the four digit matrices at the origin, or by extracting the first three coefficients of $T(yA,yR)$ in $y$. Hence $g^3\mid R+9A$. Positivity gives $g^3\le R+9A$, and $g\le\min(A,R)$ gives $g^4\le10AR$. It follows that

$$
g^{73}=g^9(g^4)^{16}\le 10^{16}A^{25}R^{16}\le10^{16}T.
\tag{5}
$$

Inequality (5) holds on every exact-trace pair with $g=29^{v_{29}(A)}$. For the second pair, $29^{146t}\le 10^{16}\cdot754\cdot29^{2k_2}<29^{2k_2+13}$. Taking integer exponents proves (4). [Kernel-checked common-divisor height inequality](../lean/PellTraceSquareClass.lean)

The terms of degree three improve this bound on a single row. The total-degree expansion of $T$ starts with $R+9A+30A^3+26A^2R$ and all subsequent terms have degree at least five. Using $R\equiv-9A\bmod g^3$ and $g^5\mid T$ gives

$$
g^5\mid R+9A-204A^3.
$$

This integer is nonzero even when $R$ is close to $204A^3$. Indeed $A,R$ are even, so it is congruent to $T\equiv2\bmod8$. Thus $g^5\le214\max(R,A^3)$. Together with $g^3\le10\max(A,R)$ and $g\le\min(A,R)$, this gives

$$
g^{269}\le214^{48}\,T^3.
\tag{6}
$$

To see this, if $A\ge g^3/10$, then $T\ge g^{91}/10^{25}$. If $R\ge g^5/214$, then $T\ge g^{105}/214^{16}$. In the remaining case $R\ge g^3/10$ and $A^3\ge g^5/214$. Cubing $T\ge A^{25}R^{16}$ gives (6) since $214^{25}10^{48}\le214^{48}$. In the first two cases $g\ge1$ and the same constant suffices.

For two indices satisfying the hypothesis of (4), insert $s\ge2t$ into (6) and use $214^{48}754^3<29^{83}$. Integer exponents then give $266t\le3k_1+41$. On the benchmark $k_j=113+128j$. If both $j$ and $j+1$ are realized in this family for $8\le j\le87$, their first digits must have different squarefree parts. The conclusion allows both parts to exceed any preassigned cutoff. [Symbolic expansion and integer boundaries](../scripts/benchmark_digit_curves.gp)

## A uniform count across scales

**For every squarefree $d$, all the benchmark exponents $k$ with $A=dh^2$ lie in fewer than $10^{20}$ intervals $[m,(269m+41)/266]$.** The integer starting points depend on $d$. For every prescribed value of $v_{29}(h)$, fewer than $10^{20}$ distinct indices are possible. In particular, if $n$ distinct indices are realized with $29\nmid A$, the chosen first digits realize at least $n/10^{20}$ distinct squarefree parts. The same lower bound holds with unrestricted valuations for $n$ chosen exponents with successive ratios at least $1.02$, since $(269m+41)/266<1.02m$ for $m\ge 18$. No numerical last index follows from this count.

For $d\ne754$ reduce $z/q$ to $z'/q'$. The residue check gives $q'=29^{k-s}$, since $29^{50s}\le A^{25}\le754q^2<29^{2k+2}$ gives $25s\le k$. Put $H=\max(z',q')$ and $H^*=\max(220,\sqrt d)$. From (3), $q'\le H\le220q'$ and $|\alpha_dq'-z'|<(5/2)(q')^{-1/8}$. Also $H\ge 29^{24k/25}$, $\sqrt d\le\sqrt A<29^{(k+1)/25}$ and $k\ge113$, so $H\ge\max(H^*,220^{32})$.

Apply the quantitative Subspace Theorem of Evertse and Ferretti to the rational vector $(z',q')$ over $\mathbf Q$, at $\infty$ and at 29. At $\infty$ use the forms $Y,\alpha_dY-X$ with exponents $0,-1-3/32$. At 29 use $X,Y$ with exponents $0,-1+1/32$. Both determinants are units of absolute value one. At infinity the second normalized form is at most $(5/2)220^{1/8}H^{-1-1/8}<H^{-1-3/32}$. At 29 the vector has norm one and $|q'|_{29}=1/q'\le220/H\le H^{-1+1/32}$. The normalized forms with exponent zero are at most one. All Galois conjugates of the rational vector coincide.

In the notation of their Theorem 3.1 there are $n=2$ variables, $R=3$ different forms, coefficient-field degree $D\le2$, and the exponents sum to $-2-1/16$. The inhomogeneous heights of the forms are at most $H^*$ since $\alpha_d^2=48256/d$. The displayed lower bound on $H$ satisfies (3.9), including $2^{32}$. Formula (3.10) gives fewer than $10^{20}$ rational lines for each $d$. Each line supplies at most one reduced fraction. Its denominator fixes $m=k-s\ge24k/25>18$. For fixed $s$ this fixes $k$. For arbitrary $s$, inequality (6) and $v_{29}(A)\ge2s$ give $538(k-m)\le6k+82$, or $266k\le269m+41$. The class $754$ is already excluded. [Evertse–Ferretti, Annals of Mathematics 177 (2013), Theorem 3.1 and (3.10), pp. 523–524](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=12)

## An exact test through the first 256 indices

Here $k\ge113$, so (3) bounds the distance from $\alpha_d29^k$ to the integer immediately below it by $(5/2)29^{-113/8}<29^{-13}$. All thirteen following base-29 digits would have to vanish. For $d\ne754$ the block is exactly

$$
\left\lfloor\sqrt{\left\lfloor 64\cdot754\cdot29^{2(k+13)}/d\right\rfloor}\right\rfloor
\pmod {29^{13}}.
$$

For each $d$, one integer square root at $k_{255}$ recovers all 256 blocks by division by powers of $29^{128}$. Among the 1,556,992 pairs with squarefree $1\le d\le10{,}000$, $d\ne754$ and $0\le j\le255$, the least block as a nonnegative integer is $3{,}627{,}509{,}211{,}666$, at $(d,j)=(5453,38)$. The script also computes this block directly at its own index. The excluded rational class follows from (1). These checks concern the first digit of the specified half-word. General period-nine half-words and larger moving squarefree parts remain open. [Integer square-root replay](../scripts/benchmark_digit_curves.gp)
