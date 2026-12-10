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

The Lean certificate proves the determinant, integral inverse, both coordinate formulas, norm formula and cubic coefficient. The unit-group and factorization arguments are given above. The standard-library replay checks the orientation classification, the two smallest norms, angular bounds and the two modular computations for the control. [Lean certificate](../lean/GaussianPellOrientations.lean) · [Python replay](../scripts/benchmark_pell_orientations.py)

[The real-coordinate norm conic](55-real-coordinate-norm-conic.md)
