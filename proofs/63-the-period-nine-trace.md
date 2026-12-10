# The exact trace of a two-parameter period-nine family

Let $A,R$ be positive even integers, $F=1+AR$, and $H$ the product of the digit matrices $C(z)=\left(\begin{smallmatrix}z&1\\1&0\end{smallmatrix}\right)$ at $z=A,AF^3,AF,AF^2$, in that order. Write $P=(HH^{\mathsf T})_{11}$, $D=(HH^{\mathsf T})_{12}$, $2t=AF^4+R$, $m=t^2+F^4$ and $T=2tP+2D$. Then $(T/2)^2+1=mP^2$. We ask when $T=26\cdot29^b$ for $b=227+256j,\ j\ge0$. The unconditional height estimates used below are $A^9F^{16}\le T\le100A^9F^{16}$. [Family and Pell identity](61-two-varying-pell-digits.md#three-growing-digits-with-an-unrestricted-trace) · [Height estimate (2)](62-squareclasses-of-period-nine-digits.md#finiteness-for-each-squarefree-part)

**The first trace $26\cdot29^{227}$ never occurs in this family. Every exact row at every index has both $A$ and $R$ above 135,270,438.** On any infinite sequence of distinct exact rows, the squarefree part of $A$, the cubefree part of $F$, and the 25th-power-free part of $R$ all tend to infinity. In particular three distinct primes must escape each fixed finite set. The part of $F$ outside that set is at least $T^{1/64-\varepsilon}$ eventually, counted with multiplicity. An explicit rational parameter gives simultaneous quartic and quintic equations for the Pell denominator. The prime factors of $m$ may vary throughout.

## Exhausting the first trace

Since $F>AR$, we have $T\ge A^{25}R^{16}\ge\min(A,R)^{41}$. The integer 41st root of $26\cdot29^{227}$ is $135{,}270{,}438$. For each auxiliary prime $q$, form the complete table of $T(a,r)\bmod q$ by multiplying the four digit matrices. A value of $A\bmod q$ is admissible if its row contains the target residue. A value of $R\bmod q$ is admissible if its column does.

| Coordinate tested | Positive even integers in range | Survivors after 20 primes | Final prime count | Final survivors |
|---|---:|---:|---:|---:|
| $A$ | 67,635,219 | 2,632 | 32 | 0 |
| $R$ | 67,635,219 | 2,057 | 31 | 0 |

At least one coordinate lies in this interval. Both possibilities have been exhausted, independently of the size of the other coordinate, the squarefree part of $A$, or primality of $P$. The script records the prime lists, the intermediate counts and a positive control for both projections. The same 41st-root cutoff at $b=483$ would be $182{,}925{,}110{,}141{,}301{,}608$. [Exact finite sieve](../scripts/benchmark_trace_fibers.py) · [Lean certificate for the first cutoff](../lean/PellTraceCube.lean)

A second sieve excludes **each coordinate throughout this same interval at every index**. Its auxiliary moduli are 29 and primes $q$ with $29^{256\cdot105}\equiv1\bmod q$. The target modulo each depends only on $j\bmod105$. For each of these 105 classes and each small even coordinate, test whether the other coordinate exists modulo every auxiliary prime. After 35 primes at most 2,017, the $A$ projection has 3,447 surviving pairs $(j\bmod105,A)$ and the $R$ projection has 2,043. Testing the remaining pairs at larger primes leaves zero in both projections, at the last primes 68,993 and 22,111 respectively. The replay verifies the period condition for each modulus. A second implementation evaluates the expanded polynomial $AT$ modulo each prime and intersects the 105 admissible index classes using bit masks. It reproduces both intermediate and final counts. [Matrix-based Python replay](../scripts/benchmark_trace_fibers.py) · [Independent C17 replay](../scripts/benchmark_trace_projection.c)

## A rational parameter at every prescribed trace

For a prescribed value $T$, define the monic quartic and quintic

$$
\begin{aligned}
B_4(w)&=w^4+6w^2+4Tw+T^2+1,\\
B_5(w)&=w^5+10w^3+10Tw^2+5(T^2+1)w+T^3+2T .
\end{aligned}
$$

Write $\widehat B_i(K,A)=A^i B_i(K/A)$. On every positive integral row, put $K=P-AD$. It is positive since the difference between the first row of $H$ and $A$ times its second row is $(1+A^2F^3,AF)$. Also $K\equiv P\equiv1\bmod A$. Direct substitution gives three integer identities

$$
\widehat B_4(K,A)=P^3,\qquad \widehat B_5(K,A)=P^4,\qquad K^2+TKA-A^2=FP^2. \tag{4}
$$

Conversely, for any rational $w$ with $B_4(w)B_5(w)\ne0$, set

$$
A=\frac{B_5(w)^3}{B_4(w)^4},\quad
F=(w^2+Tw-1)\frac{B_4(w)^2}{B_5(w)^2},\quad R=(F-1)/A .
$$

Substitution into the four digit matrices gives trace $T$, denominator $P=B_5(w)^4/B_4(w)^5$ and $(P-AD)/A=w$. Equations (4) recover the displayed formulas on every positive row, with $w=K/A$ in lowest terms. This reduces the integer problem at a given $T$ to finding the rational parameters for which $A,R$ are positive even integers. Both directions are identities over rational function fields. [Symbolic verification of both directions](../scripts/benchmark_digit_curves.gp)

Two facts constrain a descent using these equations. First, $\operatorname{Res}_w(B_4,B_5)=(T^2+4)^6$. Common roots modulo a prime therefore occur only over the benchmark discriminant $T^2+4=4mP^2$. Second, writing the first row of $H$ as $(x,y)$ gives $K^2+A^2=Px$, $2KA+TA^2=Py$ and $\gcd(x,y)=1$ by unimodularity. Thus the representation $\widehat B_4=(K^2+A^2)^2+(2KA+TA^2)^2=P^3$ has common factor **exactly $P$** in its two coordinates. Dividing by $P^2$ yields the original representation $x^2+y^2=P$. [Exact resultant and coordinate identities](../scripts/benchmark_digit_curves.gp) · [Lean common-root theorem over any integral domain](../lean/PellTraceCube.lean)

## A second digit must acquire primes of nontrivial multiplicity modulo three

Put $C=AF(3A^2F^4+5F+4)$. Direct multiplication gives

$$
\begin{aligned}
E=A(27T-FC^3)={}&9A^6F^8(F-1)(5F-2)\\
 &+A^4F^4(145F^3-57F^2-51F+44)\\
 &+27A^2(5F^4+F^3+F^2+F+1)+27(F-1).
\end{aligned}
$$

For $A\ge2,\ F\ge5$ we have $0<E<54A^6F^{10}$. Write $y=3(T/F)^{1/3}$. We have $y>C\ge3A^3F^5$, and division by $AF(y^2+yC+C^2)$ gives

$$
0<y-C<\frac{2}{AF}, \qquad (FC)^3<27F^2T<(FC+1)^3. \tag{1}
$$

The last strict upper bound uses $2/A\le1$. [Lean polynomial identity, remainder bounds and signed root gap](../lean/PellTraceCube.lean) · [Independent symbolic identity and 900 integer cube gaps](../scripts/benchmark_digit_curves.gp)

Fix a cubefree $f$ and write $F=fh^3$, $b=3k+e$ with $0\le e\le2$, $q=29^k$. Multiplying the first inequality in (1) by $h$ gives

$$
0<3(26\cdot29^e/f)^{1/3}q-hC<\frac{2}{f^{1/3}AF^{2/3}}\ll q^{-1/8}.
$$

Indeed $q\le2A^3F^{16/3}$. For each fixed $f,e$, the coefficient of $q$ is irrational since $f$ is odd and $v_2(26\cdot29^e/f)=1$. Division by $q$ yields rational approximations with error $O(q^{-1-1/8})$. Their reduced denominators are powers of 29 at most $q$, so Ridout's theorem with exponent $1+1/16$ leaves only finitely many reduced fractions. Irrationality bounds the number of $q$ for each fraction. The height bound leaves finitely many rows at each $q$. Thus each fixed $f$ occurs only finitely often. Together with the square approximation for $A$, every sufficiently large exact row has two distinct primes outside any prescribed finite set, one of odd valuation in $A$ and the other of valuation prime to three in $F$. Distinctness follows from $\gcd(A,F)=1$. [Restricted-denominator corollary of Ridout's theorem, p. 2](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/HRI2011.pdf#page=2) · [First-digit theorem](62-squareclasses-of-period-nine-digits.md#finiteness-for-each-squarefree-part)

## A third moving prime in the other coordinate

Fix a positive 25th-power-free $d$. There are only finitely many exact rows with $R=dh^{25}$. Two successive terms in a root approximation are needed, since $R$ can grow slowly compared with $A$.

Put $s=AR$ and $Y=(T/R^{16})^{1/25}$. We have

$$
0<Y-A<\frac{16}{25R},\qquad
0<A+\frac{16}{25R}-Y<\frac{1}{AR^2}. \tag{5}
$$

For the details write $V(A,F)=AT$ using the polynomial in the height estimate. Then $R^9T=s^9 V(A,1+s)/A^{10}$. Every term of $V(A,1+s)/A^{10}$ has nonnegative coefficient as a polynomial in $1/A^2$ at fixed $s\ge4$. Hence

$$
s^9(1+s)^{16}\le R^9T\le s^9V(2,1+s)/2^{10}.
$$

The two positive polynomials

$$
2^{10}(25s+16)^{25}-25^{25}s^9 V(2,1+s),\qquad
25^{25}s^{34}(1+s)^{16}-(25s^2+16s-25)^{25}
$$

have respectively 24 and 49 strictly positive coefficients after $s=4+z$. Taking positive 25th roots gives $25s+16-25/s<25RY<25s+16$. The other lower bound $Y>A$ follows from $T>A^{25}R^{16}$. [Lean positivity certificates](../lean/PellTraceCube.lean) · [Exact coefficient checks](../scripts/benchmark_digit_curves.gp)

Write $b=25k+e$, $0\le e<25$, $q=29^k$, and fix $e$. Set $\alpha=(26\cdot29^e/d^{16})^{1/25}$, so $\alpha q=h^{16}Y$. Apply the two-dimensional Subspace Theorem to integral vectors $(X,Z)$ with the forms $X,\alpha X-Z$ at infinity and $X,Z$ at 29.

- If $R\ge T^{1/100}$, take $X=q$ and $Z=h^{16}A$. The product of the four absolute values is at most $|\alpha q-Z|\ll R^{-9/25}\le T^{-9/2500}$ by the first gap in (5).
- If $R<T^{1/100}$, take $X=25qR$ and $Z=h^{16}(25AR+16)$. The second gap gives $|\alpha X-Z|<25h^{16}/(AR)$. Since $|X|_{29}\le1/q$, the product is $\ll h^{16}/A\le R^{16/25}/A\ll T^{-17/625}$, using $T\ll A^{25}R^{16}$.

In both cases the height is $O_{\alpha}(qR)$, which is at most a fixed power of $T$. Dividing the vector by its common factor $c$ divides the product by $(c/29^{v_{29}(c)})^2\ge1$. The theorem puts the primitive vectors on finitely many rational lines. On either set of vectors, $Z/X$ tends to $\alpha$ with strictly nonzero error, by (5). Thus no line can occur on an unbounded sequence, including when $\alpha$ is rational. This proves finiteness for each $d$. [Schlickewei's Subspace Theorem, Evertse, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1)

Finally $T\equiv R\bmod A$ because $P\equiv1\bmod A$ and $D\equiv0\bmod A$. Thus $\gcd(A,R)\mid T$, and $\gcd(F,AR)=1$. Enlarge any fixed prime set to contain $2,13,29$. For every sufficiently large exact row, three distinct exterior primes occur, one to odd valuation in $A$, one to valuation nonzero modulo three in $F$, and one to valuation nonzero modulo 25 in $R$. Otherwise one of the corresponding power-free parts would be drawn from a finite set.

The same three-prime conclusion holds when the trace has **any prescribed finite prime support** $\Sigma$. For $n=2,3,25$ write the trace as $T=cq^n$, with $c=\prod_{\ell\in\Sigma}\ell^{e_\ell}$, $0\le e_\ell<n$, and $q$ a positive integer supported on $\Sigma$. The first-digit square gap and (1) give the same restricted-denominator estimates, with fixed coefficients $8\sqrt{c/d_A}$ and $3(c/f)^{1/3}$. If a coefficient is rational, the strictly positive signed error eventually falls below the reciprocal of its denominator. For (5) take $\alpha=(c/d^{16})^{1/25}$ and use the coordinate forms at all finite places in $\Sigma$. Their product on $X$ is at most $1/q$. The two estimates and the distinctness argument above carry over after enlarging the excluded prime set to contain $\Sigma$.

## The shifted quadratic and the primes of $F$

There is an exact divisibility and a leading residue

$$
F^4\mid RT-R^2+1,\qquad
(RT-R^2+1)/F^4\equiv-4(A^2+1)\pmod F. \tag{2}
$$

Multiplying the four digit matrices gives $P\equiv1+A^2\bmod F$. The explicit polynomial quotient in (2) is kernel-checked. Since $P\ge A^8F^{12}>F$, primality of $P$ implies $\gcd(F,P)=1$. On these rows each prime $\ell\mid F$ satisfies $v_\ell(RT-R^2+1)=4v_\ell(F)$. On every row $4m=(AF^4+R)^2+4F^4\equiv R^2\bmod F$ and $\gcd(R,F)=1$. Consequently every prime of $F$ is coprime to $m$ and splits in $\mathbf Q(\sqrt m)$. Here $F$ is odd and $t^2<m<(t+1)^2$. The row $A=6,R=12$ gives the prime $F=73$, a prime $P$, and shifted valuation exactly four. [Lean quotient and constant term](../lean/PellTraceCube.lean) · [PARI/GP control](../scripts/benchmark_digit_curves.gp)

The 29-part has an effective bound on every exact row. Write $g=29^{v_{29}(F)}$. From $F^{16}\le T<29^{b+1}$ one has $16v_{29}(F)\le b$. Thus $g^4\mid T$ and (2) gives $g^4\mid(R-1)(R+1)$. A power of the odd prime 29 divides entirely one factor, so $g^4\le R+1$.

For a finite set of primes $S$, put $n_S=\prod_{\ell\in S}\ell^{v_\ell(n)}$ and $n_{S^c}=n/n_S$. Enlarge $S$ to include $2,13,29$. For every $\eta>0$ all sufficiently large exact rows satisfy

$$
R_S F_S^4\le R^3 T^\eta. \tag{3}
$$

Apply the $S$-adic Subspace Theorem to $(X,Y)=(TR,R^2-1)$ with forms $X,Y$ at infinity and $X,X-Y$ at the finite places of $S$. Each pair has determinant $\pm1$. By (2) the product of their absolute values is

$$
\frac{R(R^2-1)}{R_S (X-Y)_S}\le\frac{R(R^2-1)}{R_S F_S^4}.
$$

A violation of (3) makes this product smaller than $T^{-\eta}$. The height $H=TR$ is at most $T^{17/16}$. Dividing both entries by $c=\gcd(X,Y)$ divides the product by $(c/c_S)^2\ge1$ and reduces the height. The primitive vectors therefore lie on finitely many rational lines. None can contain an unbounded sequence of these rows, since $Y>0$ and $X/Y>T/R\to\infty$. This proves (3). [Schlickewei's $p$-adic Subspace Theorem, Evertse, Theorem 1.1, p. 1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1)

It follows from $F>AR$ that $F_{S^c}\ge A R^{1/4}R_S^{1/4}T^{-\eta/4}$. Also $T\le100A^9(1+AR)^{16}\le100\cdot2^{16}A^{25}R^{16}$. Taking $\eta$ sufficiently small and absorbing the constant gives $F_{S^c}\ge T^{1/64-\varepsilon}$ eventually, also for the original $S$. Note 66 improves the exponent to $1/25$ and proves $F_{S^c}\ge F^{79/81-\varepsilon}$. These bounds count prime powers with their full multiplicities. A power bound for the cubefree part or for the largest individual prime remains open. [Higher-dimensional exterior estimates](66-the-prime-factors-of-the-period-nine-digit.md)

## Comparing two indices with varying primes

Suppose two exact rows have $b_2>b_1$, set $h=29^{b_2-b_1}$, $G=\gcd(F_1,F_2)$ and $M=\max(F_1,F_2)$. Eliminating $T_1$ from the two copies of (2) using $T_2=hT_1$ gives

$$
G^4\mid hR_2(R_1^2-1)-R_1(R_2^2-1).
$$

The multiple is nonzero. A zero would imply $R_2-1/R_2=h(R_1-1/R_1)$, hence $R_2>R_1$. The reduced denominator on the left is $R_2$, while that on the right divides $R_1$. As $R_i<M/2$, the absolute value of the multiple is below $hM^3/8$. Thus $M/G>(8M/h)^{1/4}$. In particular, if $b_2-b_1=o(b_2)$ along a sequence, $M/G\ge T_2^{1/100-o(1)}$, since $T_2\le100F_2^{25}$. Growth in this quotient can also come from a change in multiplicity of a common prime. [Lean divisibility and nonvanishing](../lean/PellTraceCube.lean)

## The local trace at 13 and 29

For $\ell=13,29$, each residue $c\bmod\ell^n$ with $\ell\mid c,\ n\ge1$, occurs as a trace for exactly $\ell^n$ pairs modulo $\ell^n$. To see this, count the $\ell$ zeros modulo $\ell$ and check that at each zero one of the two first derivatives is a unit. At every step the linearized congruence has exactly $\ell$ lifts per point for each prescribed lift of the target. In particular there are exactly $13\cdot29^b$ pairs giving the required trace residue modulo $13\cdot29^b$. [Complete base counts and derivative tests](../scripts/benchmark_digit_curves.gp)

The rational parameter above also describes every one of these residues, including the lifts with nonzero target $T\bmod\ell^n$. In the coordinate $s=1/w$, let

$$
\begin{aligned}
L&=1+6s^2+4Ts^3+(T^2+1)s^4,\\
B&=1+10s^2+10Ts^3+5(T^2+1)s^4+(T^3+2T)s^5,\\
J&=\big((1+Ts-s^2)L^2-B^2\big)/s .
\end{aligned}
$$

Here $J\in\mathbf Z[T,s]$ and $J(0)=T$, since the numerator has constant term zero and linear coefficient $T$. The parametrization becomes $A=sB^3/L^4,\ R=JL^4/B^5,\ P=B^4/L^5,\ K=B^3/L^4$. At $T=0\bmod\ell$, both $L,B$ are units for all $s\bmod\ell$ at each of 13 and 29. Thus these formulas make sense for every $s\bmod\ell^n$ including $s=0$, which gives $(A,R)=(0,T)$. The inverse is $s=A/K$. Injectivity and the preceding count give bijectivity. The [second trace at 483](64-the-second-period-nine-trace.md) has only the boundary point $(0,T)$. The next open positive index in this family is 739. Other period-nine words and longer periods also remain possible for the benchmark. [Symbolic parameter and inverse, unit checks at both primes](../scripts/benchmark_digit_curves.gp)
