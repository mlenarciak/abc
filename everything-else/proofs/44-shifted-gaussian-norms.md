# Cofactors of shifted Gaussian norms at a large prime square

Let $b\ge1$, $x=29^b$, $U=13x$, and let $p$ be an odd prime with
$p^2\mid U^2+1$ and $p^4\ge x^3$. Write $\mathcal N(w)=w\bar w$ for the Gaussian norm. For a finite set $S$ of rational primes, $h_{S^c}$ is the largest divisor of the positive integer $h$ coprime to every member of $S$. Choose $\pi=r+is$ of norm $p$ with $\pi^2\mid U+i$. Such a choice exists because $p$ splits and the common Gaussian prime divisors of $U+i$ and $U-i$ lie above $2$.

**Theorem.** Fix $S\supseteq\{13,29\}$, $\zeta=a+ic\in\mathbf Z[i]$, and $\varepsilon>0$. For every sufficiently large $p$ satisfying these hypotheses,
$$
 \mathcal N(\pi^2-\zeta^2)_{S^c}>p^{4/3-\varepsilon},
 \qquad
 \mathcal N(\pi-\zeta)_{S^c}>p^{1/3-\varepsilon}.
$$
The second norm is $(r-a)^2+(s-c)^2$. The cutoff can be chosen simultaneously for any prescribed finite collection of shifts and is ineffective.

## A three-dimensional proof over the Gaussian field

The zero shift gives the norms $p^2$ and $p$, and $p\notin S$ eventually. Fix $\zeta\ne0$ and omit $p=\mathcal N(\zeta)$, the only possible prime norm with $\pi=\pm\zeta$. Put
$$
 \alpha=iU,\qquad \mu=(\alpha-1)/\pi^2,\qquad
 \beta=\pi^2-\zeta^2,\qquad \gamma=-\zeta^2,\qquad A=\mathcal N(\alpha)=U^2 .
$$
Here $\alpha-1=i(U+i)$, so $\mu$ is a Gaussian integer and $\mu(\beta-\gamma)=\alpha-1$. The row gives $A\le169p^{8/3}$ and $\mathcal N(\mu)=(A+1)/p^2$.

Take the complex place and every prime ideal $\mathfrak l$ above $S$ in $K=\mathbf Q(i)$. Use $|w|_\infty=\mathcal N(w)$ and $|w|_{\mathfrak l}=(\mathcal N\mathfrak l)^{-v_{\mathfrak l}(w)}$. Squaring all the local absolute values and the projective height in Bilu's Theorem 2.5 gives precisely these normalizations and preserves its inequality. For an integral vector $X$, its projective height $H(X)=\prod_v\max_j|X_j|_v$ is at most its complex maximum. [Bilu, *The many faces of the subspace theorem*, Theorem 2.5](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=7)

Take $X=(\alpha,\mu\beta,\mu\gamma)$. Use the three coordinate forms at the finite places. At the complex place take $X_0-X_1+X_2$, $X_1$, $X_2$. The forms are independent and the first evaluates to $1$. As $\alpha$ is an $S$-unit, the product of the absolute values of all these forms is exactly
$$
 \frac{\mathcal N(\mu)_{S^c}^2}{A}\,
 \mathcal N(\beta)_{S^c}\,\mathcal N(\gamma)_{S^c}
 \ \ll_\zeta\ \mathcal N(\beta)_{S^c}\,\frac{A}{p^4}.
$$
For each fixed $\delta>0$, any sequence with $p\to\infty$ and $\mathcal N(\beta)_{S^c}\le p^{4/3-\delta}$ has product $O_\zeta(p^{-\delta})$. Also $H(X)\ll_\zeta A\ll_\zeta p^{8/3}$, since $\mu\beta=\alpha-1-\mu\zeta^2$ and $|\mu|/|\alpha|\to0$ in the ordinary complex modulus. The product is therefore at most $H(X)^{-\delta/4}$ eventually. The number-field Subspace Theorem puts a subsequence in one proper $K$-linear subspace.

Choose a nonzero relation $c_0X_0+c_1X_1+c_2X_2=0$ on this subspace. Substitution gives
$$
 (c_0+c_1)\alpha-c_1-(c_1+c_2)\zeta^2\mu=0.
$$
After division by $\alpha$ and passage to the limit, $c_0+c_1=0$. Now $c_1+c_2\ne0$, since otherwise the relation would force all three coefficients to vanish. Thus $\mu$ is fixed on the subsequence. In particular $m=\mathcal N(\mu)$ is fixed and $mp^2=U^2+1$. In $\mathbf Q(\sqrt m)$ the algebraic integers $\sqrt m\,p+1$ and $\sqrt m\,p-1$ have product $U^2$ and difference $2$. After adjoining the places above $2,13,29$ and infinity, $(\sqrt m\,p+1)/2$ and $-(\sqrt m\,p-1)/2$ are two units summing to $1$. The two-variable unit equation has only finitely many solutions, contradicting $p\to\infty$. This proves the first inequality. [Evertse and Győry, Theorem 1.2.1](https://assets.cambridge.org/97810090/05852/excerpt/9781009005852_excerpt.pdf#page=5)

Since $\mathcal N(\beta)=\mathcal N(\pi-\zeta)\mathcal N(\pi+\zeta)$ and $\mathcal N(\pi+\zeta)\le(\sqrt p+|\zeta|)^2$, the first inequality with $\delta=\varepsilon/2$ gives the second after absorbing the fixed factor. For the four units $\zeta=1,-1,i,-i$ the norms, in this order, are $p+1-2r$, $p+1+2r$, $p+1-2s$, $p+1+2s$.

## Effective bounds for the 29-part

**Coordinate products.** For every $b\ge1$ under the same row hypotheses, a positive power $t=29^k$ dividing either $rs$ or $r^2-s^2$ satisfies
$$
 t^4<170^2x,\qquad t<14x^{1/4}.
$$
At most one of $r,s,r-s,r+s$ is divisible by $29$. Indeed, write $U+i=(A_0+iB_0)\pi^2$, put $m=A_0^2+B_0^2$, and set $D=r^2-s^2$. The imaginary part gives $B_0D+2A_0rs=1$. Both $A_0$ and $B_0$ are nonzero since $m\equiv2\pmod4$. Also $mD=A_0U+B_0$ and $2mrs=A_0-B_0U$. The bound $m^2<170^2x$ follows from $mp^2=169x^2+1$ and $p^4\ge x^3$. As $m\ge2$, we have $p<10x$. The nonzero integers $rs,D$ have size at most $p$, hence $k\le b$. The two identities now force $t\mid A_0$ in the first case and $t\mid B_0$ in the second. The coprimality from the imaginary part and $29\ne2$ give the assertion about the four factors. [Formal coordinate bounds](../lean/GaussianPade.lean)

**Unit shifts.** For every $b\ge22$ and each $\eta\in\{1,-1,i,-i\}$ one has
$$
 29^{v_{29}(\mathcal N(\pi-\eta))}\le1027x^{3/8}.
$$
The Gaussian Padé theorem applies to any $z,\nu\in\mathbf Z[i]$ with $\mathcal N(z)$ odd and prime to $29$, $\mathcal N(\nu)$ even, $\nu z^2=1-13ix$, and $x^3\le\mathcal N(z)^4$. For every $29^k\mid\mathcal N(z-\eta)$ it gives $(29^k)^8\le1027^8x^3$. Set $z=\pi$ and $\nu=-\mu$. Then $\mathcal N(z)=p$ is prime to $29$ by the row equation, and $\mathcal N(\nu)=m\equiv2\pmod4$. This verifies every input for the four displayed orders. The declaration `effective_three_eighths_cm_order_cutoff` proves the Padé bound, including the split valuations above $29$, the parity nonvanishing, and the explicit size cutoff. The shifted cofactor lower bounds above use the classical number-field Subspace Theorem. [Formal Gaussian Padé proof](../lean/GaussianPade.lean)
