# Removing two freely varying digits from a Pell half-period

Let $x=29^{227+256j}$, $U=13x$, and let $p$ be a prime with $p^2\mid U^2+1$ and $p^4\ge x^3$. Write $m=(U^2+1)/p^2$ and $t=\lfloor\sqrt m\rfloor$. The interior of the ordinary period of $\sqrt m$ is $H\operatorname{rev}(H)$, followed by the closing digit $2t$. The previous lower bound on the period gives $|H|\ge4$. For a word of positive digits, its continuant $K$ is the upper left entry of the product of the matrices $C(a)=\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$. [Fundamental Pell unit](12-supported-pell-units.md) · [Period and convergent](51-short-negative-pell-periods.md)

**Theorem.** Delete the first and last digits of $H$, leaving the word $B$. Its continuant $g=K(B)$ satisfies
$$
             p<1300^6 g^{12},\qquad
             g>\frac{x^{1/16}}{\sqrt{1300}}.
$$
This allows both deleted digits and every prime factor of $m$ to vary. In particular $g>10^{19}$ already at $j=0$. At period nine, $H=(a,b,c,d)$, so the bound reads $bc+1>x^{1/16}/\sqrt{1300}$ for arbitrary $a,d$. The constants come from the estimates below. Optimality is open.

## A uniform inequality for digit matrices

Write $H=(a,B,b)$ and $C(B)=\left(\begin{smallmatrix}g&v\\w&z\end{smallmatrix}\right)$ with $B$ nonempty. Put $e=gz-vw\in\{-1,1\}$, $n=ag+w$, and $c=bg+v$. Thus $n,c>g\ge1$ and $\gcd(n,g)=\gcd(c,g)=1$. Direct multiplication gives
$$
 C(H)=\begin{pmatrix}(nc+e)/g&n\\c&g\end{pmatrix},\qquad
 C(H)C(H)^{\mathsf t}=\begin{pmatrix}P&D\\D&S\end{pmatrix}.
$$
Here $S=c^2+g^2$, $gD=nS+ec$, $L=g^2P=n^2S+2enc+1$, and $PS-D^2=1$. The argument uses any positive integer $t$ satisfying $P\mid SD-2t$. For a Pell word, $P=p$, $U=tP+D$, and $2tD+S=P(m-t^2)$ gives this divisibility. Put $T=t/\sqrt P$. We prove the uniform alternative
$$
             T\ge\frac1{100g^2}\quad\text{or}\quad P<2{,}560{,}000\,g^8.                 \tag{1}
$$

Set $k=(SD-2t)/P$ and $J=gS-nk$. The three successive integral expressions satisfy
$$
\begin{aligned}
 J &= \frac{2nt}{P}+\frac{gS(enc+1)}{L},\\
 nJ-gec &= \frac{2n^2t}{P}+\frac{g[n(g^2-c^2)-ec]}{L},\\
 n(nJ-gec)+g &= \frac{2n^3t}{P}+\frac{g(2n^2g^2+enc+1)}{L}.
\end{aligned}                                                        \tag{2}
$$
In the last line the integer on the left is $g$ modulo $n$ and hence nonzero. Since $nc\ge4$, the formula $L=(nc+e)^2+n^2g^2$ gives $n^2c^2/2\le L\le3n^2c^2$ and $nc/(2g)\le\sqrt P\le2nc/g$.

Suppose $T<1/(100g^2)$. The first line of (2) gives $|J|\le4gT/c+5gc/n$. If $c<n/(10g)$, this is less than one, so $J=0$ and $nk=gS>0$. Positivity of $t$ then forces $e=-1$ and
$$
 n\le gS\le2gc^2,\qquad t=\frac{S(nc-1)}{2gn}\ge\frac{c^3}{4g}.
$$
This implies $T\ge c^2/(8n)\ge1/(16g)$, a contradiction. Hence $c\ge n/(10g)$.

If $n\ge\max(6g,2g^2+1)$, the second line of (2) gives
$$
 |nJ-gec|\le 4gnT/c+5g/(2n)<1.
$$
Indeed the two terms are at most $40g^2T$ and $5/12$. Therefore $nJ=gec$. Coprimality gives $c=rn$ for a positive integer $r$. Reducing $J=gS-nk$ modulo $n$ gives $r\equiv e g^2\pmod n$. The second identity now gives
$$
 t=\frac{n(c^2-g^2)+ec}{2g n^2}\ge\frac{c^2}{4gn}
$$
because $c\ge n\ge6g$. Consequently $r/n\le8T<1/2$. As $0<g^2<n/2$, the congruence forces $e=1$ and $r=g^2$. Then $g\mid c$ forces $g=1$. Every nonempty word with determinant $+1$ has even length at least two and continuant at least two. This contradiction proves $n<8g^2$.

Finally suppose $c\ge100g^3$. The third line of (2) gives
$$
 |n(nJ-gec)+g|\le4g n^2T/c+4g^3/c^2+3g/(nc)<1.
$$
The three terms are bounded by $256/10000$, $4/10000$, and $3/100$, respectively. This contradicts the nonzero integer on the left. Thus $c<100g^3$ and $P\le4n^2c^2/g^2<2{,}560{,}000\,g^8$, proving (1).

On the benchmark $t<U/p$ gives $t^3<13^3p$, so $T<13p^{-1/6}$. The first branch of (1) gives $p<1300^6 g^{12}$. The second gives the same conclusion since $g\ge1$. Taking $p\ge x^{3/4}$ proves the claimed bound. More generally, for each fixed nonempty $B$, any unbounded sequence of these integral Pell rows satisfies $\liminf t/\sqrt P\ge1/(100K(B)^2)$, irrespective of the arithmetic support of its traces.

For a period-nine control take $H=(3,1,1,38)$ and $t=212$. One obtains the prime $P=72949$, $U=15485992$, and $m=45065$. Here $U^2+1=mP^2$ and $U^3<13^3P^4$. This is an ordinary small trace outside the benchmark, with $g=2$.

The Lean and exact arithmetic companions cover the residue identities and numerical thresholds. The inequalities in (1) are proved above. The checker enumerates both determinant signs, tests the least positive representative of each compatible congruence, and recovers the actual ordinary periods. Larger representatives only increase $T$. [Lean certificates](../lean/PellMiddleContinuant.lean) · [Exact arithmetic check](../scripts/benchmark_middle_continuant.py)
