# The Gaussian directions representing one and their exact norms

Let $j\ge0$, $b=227+256j$, $x=29^b$, $U=13x$, and suppose a prime $p$ satisfies $p^2\mid U^2+1$ and $p^4\ge x^3$. Write $m=(U^2+1)/p^2$, keeping all square factors. Choose a Gaussian prime $\pi$ of norm $p$ dividing $U+i$ and put $\alpha=(U+i)/\pi^2$. This quotient is integral since $U+i$ and $U-i$ are coprime at odd primes. The Gaussian norm is $Nw=w\bar w$.

**Theorem.** Among all Gaussian integers $\gamma$ of norm $m$, precisely $\pm\alpha,\pm\bar\alpha$ give a form $\operatorname{Im}(\gamma w^2)$ representing $1$ over the Gaussian integers. For $\gamma=\alpha$, the real coordinate never equals $\pm1$. The norms of the directions $w$ with imaginary coordinate $\pm1$ run through **every** positive negative-Pell denominator of $m$, starting with $p$ and $p(4U^2+1)$. Exactly four directions occur at each such norm.

## An integral change of basis

Set $\beta=\overline{\alpha\pi}$. The determinant of the columns $\pi,\beta$ is $\operatorname{Im}(\bar\pi\beta)=\operatorname{Im}(\overline{U+i})=-1$. Thus every Gaussian integer has unique integer coordinates $w=\pi X+\beta Y$. Multiplying out gives
$$
\alpha w^2=(U+i)X^2+2mpXY+m(U-i)Y^2,\qquad
Nw=p(X^2+mY^2)+2UXY .
$$
In particular $\operatorname{Im}(\alpha w^2)=X^2-mY^2$. Replacing $Y$ by $-Y$ makes the equivalence determinant $+1$. Also $U\equiv2\pmod5$, and the size hypothesis gives $p>5$. Hence $5\mid m$ and $\operatorname{Re}(\alpha w^2)\equiv2X^2\pmod5$, excluding both $1$ and $-1$.

The unit $\varepsilon=U+p\sqrt m$ generates the units greater than one at the positive real embedding in the sense that they are its positive powers. Indeed it generates the unit group of the maximal order up to sign and belongs to $\mathbf Z[\sqrt m]$. [Note 12](12-supported-pell-units.md)

Consequently all unit-coordinate directions are given by $X+Y\sqrt m=\pm\varepsilon^k$, $k\in\mathbf Z$. Their norm is the coefficient of $\sqrt m$ in $\varepsilon(X+Y\sqrt m)^2=\varepsilon^{2k+1}$. Opposite odd exponents give the same coefficient because $\varepsilon^{-d}=-\bar\varepsilon^d$ for odd $d$. For positive odd $d$ the coefficient $(\varepsilon^d+\varepsilon^{-d})/(2\sqrt m)$ increases strictly. This proves the claimed multiplicity and identifies the second norm as the coefficient of $\varepsilon^3$, namely $p(4U^2+1)$.

## Classifying the representations of the cofactor

If $N\gamma=m$ and $\operatorname{Im}(\gamma w^2)=1$, write $\gamma w^2=T+i$. Then $T^2+1=m(Nw)^2$. Reduction of the real coordinate of a positive odd power of $\varepsilon$ modulo $m$ gives $T\equiv\pm U\pmod m$, since $U^2\equiv-1\pmod m$. As $\gamma\mid m$, it follows that $\gamma$ divides $U+i$ or $-U+i$.

For either target the norm $m$ determines a divisor up to a Gaussian unit. Indeed each odd prime $q\mid m$ splits because $U^2\equiv-1\pmod q$. At most one of the two factors over $q$ divides the target since its imaginary part is one. The norm forces its exponent in $\gamma$ to be $v_q(m)$. The single factor above $2$ is determined as well since $m\equiv2\pmod8$. Thus $\gamma$ is an associate of $\alpha$ or $\bar\alpha$. The $\pm i$ multiples would require a real coordinate $\pm1$, excluded above even after conjugation. Each of the four remaining associates works by taking $w$ among $\pi,i\pi,\bar\pi,i\bar\pi$. This proves the classification for arbitrary factorization of $m$.

## An angular inequality in every integral direction

Write $n=Nw$ and $A+iB=w\bar\pi$, so $A^2+B^2=pn$. Neither coordinate of $\alpha w^2$ can vanish for $w\ne0$, since its norm $mn^2$ is nonsquare. For $0<n<p$ set $e=v_2(n)$. Removing $(1+i)^e$ from $w$ leaves a direction of odd norm below $p$. Its two coordinates after squaring and multiplication by $\alpha$ are odd since $m\equiv2\pmod8$, and the theorem excludes $\pm1$. Both original coordinates therefore have absolute value at least $3\cdot2^e$. From $p^2\alpha w^2=(U+i)(A+iB)^2$ we obtain
$$
2U|AB|\ge p(3\cdot2^e p-n),\qquad
U|A^2-B^2|\ge p(3\cdot2^e p-n).
$$
In particular $\min(|A|,|B|)\ge p^{3/2}/(U\sqrt n)$ for *every* direction $0<n<p$. [Other direction-dependent bounds](45-gaussian-pell-forms.md)

## Period nine on the exact trace progression

A period-nine control keeps the sparse trace and prime denominator while dropping the size hypothesis. Take $p=137=11^2+4^2$. The order of $29^{256}$ modulo $137^2$ is $2329$, and $13\cdot29^{227+256\cdot2299}\equiv12156\pmod{137^2}$. The latter squares to $-1$ and equals $100$ modulo $137$. Thus for every $j\equiv2299\pmod{2329}$, $U/p=t+100/137$ for $t=\lfloor\sqrt m\rfloor$. The even-length tail of this rational number is $(1,2,1,2,2,1,2,1)$. By Note 12 the convergent $U/p$ is fundamental, so this tail followed by $2t$ gives the minimal period of length nine. This control does not decide whether a benchmark exception can have period nine. [Fundamental convergent and period](51-short-negative-pell-periods.md)

## The interior digits cannot be a repeated block

On every exceptional row let $[t;\overline{W,2t}]$ be the ordinary continued fraction of $\sqrt m$ with its minimal period. The interior palindrome $W$ cannot be the concatenation of $h\ge2$ copies of any shorter word. Both the repeating block and its digits may vary with the row.

Indeed suppose $W=B^h$ denotes such a concatenation. Its palindrome symmetry makes $B$ a palindrome as well. Write $M(B)$ for the product of the digit matrices $\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$. The two symmetric matrices
$$
 M(B)=\begin{pmatrix}u&v\\v&w\end{pmatrix},\qquad
 M(B)^h=\begin{pmatrix}p&D\\D&C\end{pmatrix}
$$
commute, so $(u-w)D=v(p-C)$. The fundamental convergent gives $U=tp+D$, and the even length of $W$ gives $pC-D^2=1$. Substituting in $U^2+1=mp^2$ yields $2tD+C=p(m-t^2)$. Together with commutation this implies $p\mid (2tv-u+w)D$. Since $\gcd(D,p)=1$, the multiplier $2tv-u+w$ is divisible by $p$. If it vanished, commutation and $v>0$ would give $2tD+C=p$, whence $m=t^2+1$ has period one. Every exceptional period is at least nine. [Period bound](51-short-negative-pell-periods.md)

Positive continued-fraction digits give $1\le v\le u$, $0\le w\le u$, and nonnegative matrix multiplication gives $p\ge u^h$. Therefore $p\le|2tv-u+w|\le(2t+1)u$ and $p^{1-1/h}\le2t+1$. In particular $p\le(2t+1)^2<9m$. On an exceptional row $m<170\sqrt{x}$ and $p\ge x^{3/4}$, contrary to $x^{1/4}>1530$. A primitive interior palindrome can still have bounded digits.

For comparison $\sqrt{58}=[7;\overline{1,1,1,1,1,1,14}]$ has fundamental negative Pell solution $(U,p)=(99,13)$. It realizes a repeated interior block and $2t-1=p$. Its trace and size are outside the benchmark. [Exact period checks](../scripts/benchmark_pell_orientations.py)

## Repeated blocks on both sides of a palindrome

The same restriction has a quantitative extension to interior words which are themselves primitive. Write
$$
  W=B^h V\operatorname{rev}(B)^h,\qquad h\ge1,
$$
where $B$ is nonempty and $V$ is a palindrome, possibly empty. Let $H_B,H_V$ be the largest entries of the respective digit matrices, using the identity matrix for the empty word. Then
$$
                   p\le H_B^2\big((2t+1)^2+4H_V^2\big).
$$
In particular **every such decomposition on a benchmark exception satisfies $\max(H_B,H_V)>x^{1/8}/40$**, uniformly in the number of copies $h$.

Write $L=M(B)=\left(\begin{smallmatrix}u&v\\w&z\end{smallmatrix}\right)$, $T=M(V)=\left(\begin{smallmatrix}P_0&D_0\\D_0&C_0\end{smallmatrix}\right)$ and $S=M(W)=\left(\begin{smallmatrix}p&D\\D&C\end{smallmatrix}\right)$. Then $S=L^hT(L^\mathsf{t})^h$. For $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ the identity $LJL^\mathsf{t}=(\det L)J$ implies
$$
 LS-SL^\mathsf{t}=EJ,\qquad
 E=(\det L)^h\big((u-z)D_0+v C_0-wP_0\big).
$$
Thus $|E|\le2H_BH_V$ independently of $h$. Indeed $0\le z\le u$, so the absolute value of the difference of the two nonnegative terms $(u-z)D_0+vC_0$ and $wP_0$ is bounded by the larger term.

Set $L_0=2tv-u+z$. The $(1,2)$ entry of $LS-SL^\mathsf{t}$ and the equation $2tD+C=p(m-t^2)$ give
$$
             L_0D+E=p\big(v(m-t^2)-w\big).
$$
Since $D^2\equiv-1\bmod p$, this gives $p\mid L_0^2+E^2$. Every interior digit is at most $t$. Indeed the corresponding complete denominator is at least two before the closing digit and the numerator of the complete quotient is at most $t+\sqrt m<2t+1$. The last digit $a$ of $B$ consequently gives $u/v\le a+1\le t+1$ by the continuant recurrence. On the benchmark $t\ge2$ because $5\mid m$ and $m$ is even. Hence $0<(t-1)v\le L_0\le(2t+1)H_B$. The positive multiple $L_0^2+E^2$ proves the bound.

At least one of $(2t+1)H_B$ and $2H_BH_V$ is at least $\sqrt{p/2}$. Since $2t+1<3\sqrt m<3\sqrt{170}\,x/p$, the first alternative gives $H_B\gg p^{3/2}/x\ge x^{1/8}$. The second gives $H_BH_V\gg\sqrt p\ge x^{3/8}$. Explicitly, if both heights were at most $x^{1/8}/40$, then $m<170\sqrt{x}$ and the displayed bound would give $p<(1530/40^2+4/40^4)x^{3/4}<x^{3/4}$. This excludes long repetitions around a small middle block, even when the interior palindrome is primitive. It leaves unrestricted digit patterns open.

For example $\sqrt{1898}=[43;\overline{1,1,3,3,1,1,86}]$ has prime fundamental denominator $53$. The interior is primitive and has $B=(1)$, $h=2$, $V=(3,3)$. Here $L_0=85$, $E=-6$ and $L_0^2+E^2=137\cdot53$. [Integral matrix and period checks](../scripts/benchmark_pell_orientations.py)

The Lean certificates prove the determinant, integral inverse, both coordinate formulas, norm formula and cubic coefficient. They also prove the repeated-word multiplier identities, nonvanishing, denominator bound, two-dimensional alternating-form identity and exact quotient of the sum of squares. The unit-group and factorization arguments and the application to continued-fraction blocks are written proofs. The standard-library replay checks the orientation classification, the two smallest norms, angular bounds, periods and block decompositions. [Gaussian certificate](../lean/GaussianPellOrientations.lean) · [Continued-fraction certificates](../lean/FirstPellRemainder.lean) · [Python replay](../scripts/benchmark_pell_orientations.py)

[The real-coordinate norm conic](55-real-coordinate-norm-conic.md)

## A stronger bound from the prime square

For $W=B^h V\operatorname{rev}(B)^h$ with the same heights as above,
$$
 \max(H_B,H_V)\ge (p/16)^{1/5}\ge16^{-1/5}x^{3/20}.
$$
For $h\ge3$ the central word itself satisfies $H_V>4^{-6/5}p^{2/5}$. In particular the middle cannot be empty, including when $B$ is asymmetric.

Write $M=2tv-u+z$ for the positive multiplier above. Then $M<40xH_B/p$, $|E|\le2H_BH_V$, and $M\equiv UE\pmod p$. Indeed $E\equiv-MD\equiv-MU$ and $U^2\equiv-1$. Choose $p=r^2+s^2$, $r\equiv Us\bmod p$. The two integers $(rM+sE)/p$ and $(sM-rE)/p$ have sum of squares $n=(M^2+E^2)/p\ge1$ and give Gaussian coordinates $(M,E)$ in Note 45. Also $H_B^{2h}H_V\le p\le4^hH_B^{2h}H_V$, by keeping the product of the upper left entries for the lower bound and bounding each two-by-two matrix multiplication for the upper bound. [Quintic coordinate inequality, with common divisor 1](45-gaussian-pell-forms.md)

If $h\ge3$ and $2|E|\le\sqrt p$, then $H_B\le p^{1/6}$ and $n\le1600x^2p^{-8/3}+1/4\le1601$. Since $16\cdot169\cdot1601^5<29^{56}\le x^{1/4}$, the quintic applies: $16U^2 n^5\le p^3$. It gives $|E|>(p^4/(1521x^2))^{1/5}>x^{1/5}/5$. On the other hand $M^2=pn-E^2\ge3p/4$, so $H_B>p^{3/2}/(80x)$ and
$$
 |E|\le2p/H_B^5<2\cdot80^5 x^5/p^{13/2}\le2\cdot80^5x^{1/8}.
$$
These contradict $10\cdot80^5<29^{17}\le x^{3/40}$. Thus $2|E|>\sqrt p$. Combining this with $|E|\le2H_BH_V$ and $H_B^{2h}H_V\le p$ gives
$$
 H_V>4^{-2h/(2h-1)}p^{(h-1)/(2h-1)}\ge4^{-6/5}p^{2/5}.
$$
For $h\le2$ the upper matrix bound gives $p\le16\max(H_B,H_V)^5$ directly. For $h\ge3$ use $\max(H_B,H_V)>p^{1/4}/2\ge(p/16)^{1/5}$, since $p\ge16$.

A control for the hypotheses has $m=197405$, $t=444$, $W=(3,3,3,4,6,6,4,3,3,3)$, $p=803389$, $U=356948002$, $M=885$, $E=142$ and $n=1$. Here $2|E|<\sqrt p$ despite the prime square and $13^3p^4>U^3$. The sparse trace condition fails and $16U^2>p^3$, outside the quintic range. [Exact control](../scripts/benchmark_shared_words.py)
