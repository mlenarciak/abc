# Removing any two digits of the Pell half-period

Let $x=29^{227+256j}$, $U=13x$, $p^2m=U^2+1$ and $p^4\ge x^3$, with $p$ prime. Write the first half of the interior Pell palindrome as
$$
                          A,\ a,\ B,\ b,\ R
$$
where $a,b$ are **any two positions** and each intervening word may be empty. Let $K$ denote the continuant, with $K(\varnothing)=1$. All the words, digits, lengths and prime factors of $m$ can vary together.

**Theorem.** For all sufficiently large benchmark rows, uniformly in the chosen positions,
$$
                       K(A)K(B)K(R)>p^{1/500}.
$$
At a fixed half-length $k\ge3$, the third-largest digit exceeds $p^{1/(500(k-2))}-1$ eventually. In particular at period nine **three of the four digits** must grow on a power scale. For this consequence choose the two largest digits and use $K(W)\le\prod_{d\in W}(d+1)$ on the rest. The proof does not give a numerical starting index. For the special choice of the two ends of the half-word, Note 58 gives the larger exponent $1/12$ and an explicit constant on every row. [Note 58](58-middle-pell-continuant.md)

## Two digit positions in a unimodular matrix

For a digit $a$ use $C(a)=\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$. Denote the digit matrices of $A,B,R$ by the same letters. Write
$$
 A=\begin{pmatrix}i&j_0\\k_0&l\end{pmatrix},\quad
 B=\begin{pmatrix}g&v\\w&z_0\end{pmatrix},\quad
 \lambda=\det A,\quad e=\det B,\quad
 RR^{\mathsf t}=\begin{pmatrix}h&h_{12}\\h_{12}&h_{22}\end{pmatrix}.
$$
The signs are $\pm1$, and $i,g,h$ are positive. Put
$$
 s_0=bg+v,\quad n=i(ag+w)+j_0g,\quad c=h s_0+h_{12}g,\quad d=eih,\quad S=c^2+g^2 .
$$
Let $V,W$ be the rows of $AC(a)BC(b)R$ and put $V_0=(s_0,g)R$. Then $iW=k_0 V+\lambda V_0$ and $gV=nV_0+ie(1,0)R$. Define
$$
 P=V\cdot V,\quad D=V\cdot W,\quad C=W\cdot W,\quad
 D_0=V\cdot V_0,\quad C_0=V_0\cdot V_0 .
$$
The fundamental Pell convergent gives $P=p$, $U=tP+D$, $t=\lfloor\sqrt m\rfloor$ and $P\mid CD-2t$. In particular $0<t<13P^{1/3}$. Taking scalar products and using $\det(RR^{\mathsf t})=1$ gives
$$
 h C_0=S,\quad ghD_0=nS+dc,\quad
 L=g^2hP=n^2S+2dnc+d^2=(nc+d)^2+n^2g^2.
$$
Since $PC_0-D_0^2=i^2$, expansion gives
$$
 i^3CD=P(k_0^3P+3k_0^2\lambda D_0+3k_0 C_0)+\lambda C_0D_0-2k_0i^2.
$$
Thus $u=\lambda(2i^3t+2k_0i^2)$ satisfies $v_0=(C_0D_0-u)/P\in\mathbf Z$. With $J=gS-hnv_0$ the three integer remainders are
$$
\begin{aligned}
 J&=\frac{hnu}{P}+\frac{gdS(nc+d)}{L},\\
 nJ-gdc&=\frac{hn^2u}{P}+\frac{gd^2[n(g^2-c^2)-dc]}{L},\\
 n(nJ-gdc)+gd^2&=\frac{hn^3u}{P}+\frac{gd^2(2n^2g^2+dnc+d^2)}{L}.
\end{aligned}                                                    \tag{1}
$$
The identities allow the prefix and suffix to have either determinant. [Pell convergent and period](51-short-negative-pell-periods.md) · [Lean identities](../lean/PellTwoPositions.lean)

## The size bounds force one exact line

Suppose there is a sequence $P\to\infty$ with $K(A)K(B)K(R)\le P^\eta$, $\eta=1/500$. Pass to a subsequence so that logarithms to base $P$ of the following positive quantities converge. Use $G,H,\Delta,\alpha,\gamma,\nu$ for the limiting exponents of $g,h,|d|,n,c,|u|$. All are bounded: $i,g\le P^\eta$, $k_0\le i$, $h\le2P^{2\eta}$, $c\ge g$, and $nc\ge ih=|d|$. From $L\le5n^2c^2$ we first have $nc\ge P^{1/2}/\sqrt5$, so $|d|/(nc)\to0$. Then $L\asymp n^2c^2$ and the remaining bounds follow. In particular, with $s=\alpha+\gamma$,
$$
 0\le G\le\eta,\quad 0\le H\le2\eta,\quad 0\le\Delta\le3\eta,\quad
 s=\tfrac12+G+H/2\in[\tfrac12,\tfrac12+2\eta],\quad \nu\le\tfrac13+3\eta .
$$
Below, a negative upper exponent makes a quantity tend to zero. An integer with that property vanishes eventually.

If $\alpha-\gamma>10\eta$, the terms in the first line of (1) have upper exponents $-1/6+7\eta$ and $G+\Delta+\gamma-\alpha<0$. Hence $J=0$ and $n\mid gS$, so $\alpha\le G+2\gamma$. The same identity gives $|u|=|d|S|nc+d|/(gh^2n)$, with exponent at least $3\gamma-5\eta$. These force
$$
 (1/2-\eta)/3\le\gamma\le1/9+8\eta/3,
$$
an empty interval at $\eta=1/500$. We may therefore take $\alpha\le1/4+6\eta$ and $\gamma\ge1/4-5\eta$.

If $\alpha\le20\eta$, use the third line. The first term has upper exponent $-2/3+65\eta$. In the second term $dnc$ dominates $2n^2g^2$ and $d^2$, since $s+\Delta\ge1/2$ and their exponents are at most $42\eta$ and $6\eta$. The second term has upper exponent $10\eta-1/2$. Consequently the left side vanishes. Solving for $u$ gives $|u|=d^2|2n^2g^2+dnc+d^2|/(gh^2n^3)$, with exponent at least $1/2-65\eta>1/3+3\eta$. This is impossible.

We have $\alpha>20\eta$. The terms in the second line have upper exponents $-1/6+17\eta$ and $7\eta-\alpha$. Thus $nJ=gdc$ exactly. Since $\gamma>G$ and $nc\gg |d|$, the term $nc^2$ dominates the bracket when solving for $u$:
$$
 u=\frac{d^2[n(c^2-g^2)+dc]}{gh^2n^2},\qquad
 2\gamma-\alpha\le\tfrac13+8\eta,\qquad
 \alpha\ge\tfrac29-\tfrac83\eta .
$$
By its definition $J\equiv g(c^2+g^2)\pmod n$. Multiplying by $(gd)^2$ and using $nJ=gdc$ gives $n\mid (gd)^2(J-g^3)$. The upper exponent of the absolute value of this multiple is at most
$$
 2(G+\Delta)+\max(G+\Delta+\gamma-\alpha,3G)
       \le\tfrac1{18}+\tfrac{58}{3}\eta
       <\tfrac29-\tfrac83\eta\le\alpha .
$$
Thus it is zero, $J=g^3$ and $dc=g^2n$. This is an exact equality on all sufficiently large rows of the subsequence. It forces $d>0$, $e=1$, and the displayed expression for $u$ simplifies to $u=g^3n/h^2>0$. Hence $\lambda=1$.

## The surviving equation forces a fifth power of a Pell unit

Put $Z=gn/d>0$. Then $c=gZ$, $n=ihZ/g$, and substitution gives
$$
 P=\frac{i^2h}{g^2}(Z^4+3Z^2+1),\qquad D_0=iZ(Z^2+2),\qquad u=g^2iZ/h.
$$
Since $iD=k_0P+D_0$ and $u=2i^3t+2k_0i^2$, we obtain
$$
                   2U=uP/i^3+2D_0/i=Z(Z^4+5Z^2+5).                 \tag{2}
$$
The rational number $Z$ is an algebraic integer by the monic equation (2), so it is a positive integer. The polynomial $Z^4+5Z^2+5$ has no root modulo 2, 13 or 29. Its value exceeds one and therefore cannot divide $2U=26\cdot29^{227+256j}$. The three residue tests and the exclusion for every exponent $b$ are proved in Lean. This contradiction proves the theorem.

There is also a trace-independent interpretation of the contradiction when the unit is fundamental in the maximal order. Let $\xi=(Z+\sqrt{Z^2+4})/2$. Then $\xi-\xi^{-1}=Z$ and $\xi^5-\xi^{-5}=2U$, whence $\xi^5=U+\sqrt{U^2+1}=U+p\sqrt m$. As $\xi$ is a quadratic algebraic unit and its fifth power generates $\mathbf Q(\sqrt m)$, it belongs to that same field. It is a smaller unit greater than one. The benchmark fundamentality theorem supplies this second contradiction. [Supported Pell units](12-supported-pell-units.md)

The size argument above is a written proof. Its matrix identities, fifth-power algebra and final trace exclusion have Lean certificates. Exact symbolic and integer controls include empty blocks, both determinant signs, a fifth-power family without the trace restriction, and two distinguished digits away from the endpoints. [Lean certificates](../lean/PellTwoPositions.lean) · [PARI/GP checks](../scripts/benchmark_digit_curves.gp)

## Three growing digits with an unrestricted trace

Neon's period-nine construction gives a control for the remaining case. Fix $r\ge1$, put $F=1+4r$, $t=F^4+r$, and take the half-word $(2,2F^3,2F,2F^2)$. With $P,D,C$ as above, multiplication gives $2tD+C=PF^4$, so $m=t^2+F^4$ and $U=tP+D$ satisfy $U^2+1=mP^2$. The period is the indicated half-word, its reverse, and $2t$: the convergent matrix gives the fixed point $\sqrt m$, and the unique largest digit $2t$ makes this period minimal. The product of the half-word's digits is $16F^6$, so $P\ge256F^{12}$. Also $D<P$ and $t+1\le2F^4$, giving $P^4>32U^3$. Thus an infinite family with exactly three power-sized digits meets the relative size test with room to spare.

At $r=42$ the denominator $P=138957026132185269823611206233$ is prime. Here $m=665416678520292890$ is squarefree, and the fundamental unit of the maximal order has norm $-1$ and trace $2U$. The trace parameter $U$ is $4\bmod13$ and $27\bmod29$. Only the exhibited member is asserted here to have prime denominator and this maximal-order property. The example explains why extending the two-position argument calls for arithmetic information about the specified trace. [Symbolic identity, primality, and maximal-order computation](../scripts/benchmark_digit_curves.gp)

For the **entire** displayed subfamily with first digit 2, the trace condition already fails modulo 3. More generally let $A,R$ be arbitrary positive even integers, $F=1+RA$, half-word $(A,AF^3,AF,AF^2)$, $2t=AF^4+R$, and write $T=2U=(AF^4+R)P+2D$. If $A\equiv2\pmod3$, the three possible residues $R=0,1,2$ give $T\equiv2,0,2$ respectively. The required residue $26\cdot29^{227+256j}$ is always 1. This eliminates the 30-digit control's whole residue class, independently of primality.

There is an exact limit to this type of test on the full two-parameter construction. **For every fixed modulus $M$ and every benchmark index $j$, infinitely many genuine integral period-nine rows in this construction have $T\equiv26\cdot29^{227+256j}\pmod M$, have $P\equiv1\pmod M$, and satisfy the relative size test.** Both $P$ and $T$ are integer polynomials in $A,R$. At $A=0$ the product of the four digit matrices is the identity, so $P(0,R)=1$ and $T(0,R)=R$. Take positive even $A\equiv0\pmod M$ and positive even $R$ equal to the indicated even target modulo $M$. The polynomial identity $2tD+C=PF^4$ gives $m=t^2+F^4$ and $U^2+1=mP^2$ for these positive parameters. The unique largest digit $2t$ gives the minimal period nine as above. Finally $P\ge A^8 F^{12}$ and $U<(t+1)P\le AF^4P$, so $P^4>A^5 U^3$. Varying $A$ gives distinct rows. This addresses tests of the exact trace and coprimality of $P$ to any fixed finite set. Primality of $P$ for infinitely many such rows, and equality of the trace over the integers, remain open. [Polynomial specialization and residue checks](../scripts/benchmark_digit_curves.gp)

**The cofactor primes can move simultaneously in these rows.** On each fixed modulus and target just constructed one can require arbitrarily many distinct, arbitrarily large primes to have odd valuation in $m$ and to be coprime to $P$. To arrange the latter condition choose an allowed positive even $R$ outside the zero set of the resultant in $A$ of $P(A,R)$ and $4m(A,R)$. This resultant is a nonzero polynomial in $R$. At $R=2$ the two degrees in $A$ are 20 and 10 (their generic degrees), and the integer resultant is 1 modulo 3. Put $A=2MN$ with $N$ a positive integer. Then $m(N)=t(N)^2+F(N)^4$ is an integer polynomial of degree ten and its leading coefficient is a square. For every $N\ge1$ it lies strictly between $t(N)^2$ and $(t(N)+1)^2$, since $F^4<2t+1$. Thus it has an irreducible polynomial factor $f$ of odd multiplicity over $\mathbf Q$: otherwise the square leading coefficient would make $m$ a rational polynomial square. Take a primitive integral representative of $f$. Infinitely many primes divide its nonzero values by Schur's theorem. Omit primes dividing the content, leading coefficients, the discriminant of $f$, its resultants with the other irreducible factors, and the fixed nonzero resultant of $P$ and $4m$. At a root modulo any remaining prime $q$, exactly one of the $q$ lifts modulo $q^2$ remains a root; a different lift makes $v_q(f)=1$. All other factors are nonzero modulo $q$, so $v_q(m)$ is odd. The Chinese remainder theorem realizes any finite number of these lift conditions together. One can at the same time force an arbitrarily large prime factor of $P(N)$ by applying Schur to that nonconstant polynomial and adding an ordinary root at a fresh prime to the same system. [Schur's theorem on prime divisors of polynomial values](https://projecteuclid.org/journals/functiones-et-approximatio-commentarii-mathematici/volume-35/issue-none/Primes-in-Certain-Arithmetic-Progressions/10.7169/facm/1229442627.pdf#page=3)

For instance take $M=3\cdot13\cdot29=1131$, $R=754$, $A=2262N$. Every $N\equiv1898799368959\pmod{2274766782289}$ gives valuation exactly one at all of $101,109,137$ in $m$ while preserving the benchmark trace residue and $P\equiv1\pmod{1131}$. These simultaneous conditions give ordinary near misses with varying cofactor primes. The theorem about actual benchmark primes is the two-position exclusion above. [Exact simultaneous valuations](../scripts/benchmark_digit_curves.gp)
