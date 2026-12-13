# The $q$-part of a fixed polynomial on large square-divisor rows

Let $q$ be a prime, $c$ a fixed nonzero integer prime to $q$, and $1/2<\theta_0<1$. Put $x=q^b$ for $b\ge1$. Consider integers $z,m$ with
$$
 mz^2=1+c^2x^2,\qquad |z|\ge x^{\theta_0}.
$$
These conditions give $m>0$ and $q\nmid z$. For a fixed nonzero $\Psi\in\mathbf Z[T]$, let $e$ be the greatest multiplicity of a root of $\Psi$ in $\mathbf Z_q^\times$, taking $e=0$ if there are no such roots.

**Theorem.** For every $\varepsilon>0$, all rows with $\Psi(z)\ne0$ satisfy
$$
 q^{v_q(\Psi(z))}\ll_{c,q,\theta_0,\Psi,\varepsilon}
     x^{e\theta_0(1-\theta_0)+\varepsilon}.
$$
When $e=0$ the left side is bounded independently of $b$. On the benchmark $c=13$, $q=29$, $\theta_0=3/4$, every fixed squarefree polynomial therefore gives an upper bound $O_{\Psi,\varepsilon}(x^{3/16+\varepsilon})$. This includes both neighbors, $z^2+1$, $\Phi_7(z)$, and $\Phi_{28}(z)$. The theorem gives an ineffective constant. The zero-value condition is necessary for an all-rows statement. For example $c=1$, $q=7$, $b=1$, $z=5$, $m=2$, $\theta_0=3/4$, and $\Psi=T-5$ satisfy the row conditions.

## All nonzero residues modulo 29 and the cofactor neighbor

On the benchmark, take $\Psi(T)=T^{28}-1$. Every nonzero residue modulo $29$ is a root, and $28T^{27}$ is a $29$-adic unit at each of them. Hensel's lemma gives one simple root in each residue class. Since $|z|\ge x^{3/4}>1$, no integer row has $z^{28}=1$. Thus for every $\varepsilon>0$,
$$
 29^{v_{29}(z^{28}-1)}\ll_\varepsilon x^{3/16+\varepsilon}.
$$
For an exceptional prime $z=p$, let $\omega(p)$ be the unique $28$th root of unity congruent to $p$ modulo $29$. All the other root differences are units, giving $v_{29}(p^{28}-1)=v_{29}(p-\omega(p))$. In particular the valuation of the integer Fermat quotient $(p^{28}-1)/29$ is $v_{29}(p^{28}-1)-1$. It counts the extra powers of $29$ in the congruence $p^{28}\equiv1$ beyond the first. The bound gives $v_{29}(p^{28}-1)\le(3/16+\varepsilon)b+O_\varepsilon(1)$.

For the other factor $m$ in $mz^2=1+169x^2$, the identity
$$
 z^2(m-1)=169x^2-(z^2-1)
$$
transfers the estimate to $m-1$. Indeed $T^2-1$ has two simple $29$-adic roots, and $z\ne\pm1$. Choose $0<\varepsilon'<\min(\varepsilon,2-3/16)$. The theorem gives $29^{v_{29}(z^2-1)}\ll_{\varepsilon'}x^{3/16+\varepsilon'}<x^2$ for all sufficiently large $b$. The two terms on the right then have distinct valuations, so $v_{29}(m-1)=v_{29}(z^2-1)$. Also $m=1$ is impossible since $169x^2+1$ lies strictly between consecutive squares. Absorbing the finitely many smaller rows gives $29^{v_{29}(m-1)}\ll_\varepsilon x^{3/16+\varepsilon}$ on every benchmark row. This applies to $m=D$ when $DY^2=169x^2+1$ and $Y^4\ge x^3$. Both bounds allow an arbitrarily small positive exponent loss.

## No fixed curve contains an unbounded sequence of rows

Suppose a nonzero polynomial in $Z,M$ vanishes at infinitely many rows with $b\to\infty$. One geometrically irreducible plane curve component $C$, defined over a number field $K$, contains infinitely many. Put $f=MZ^2-1$. The functions $Z$ and $f$ are nonconstant there by their values on the sequence. On the affine open $C_f$ defined by $f\ne0$, the three functions $Z,M,1/f$ take $S$-integral values for fixed $S$ containing the infinite places and the primes above $cq$.

Pass to the normalization of $C_f$, omitting the finitely many singular images. Each remaining $K$-point lifts to a $K$-point since normalization is an isomorphism over the smooth locus. Its coordinate ring is finite over $K[Z,M,1/f]$ on this component. Choose finitely many integral generators and enlarge $S$ to clear the coefficients in their monic equations. The lifted points are then $S$-integral, since the ring of $S$-integers is integrally closed. Siegel's theorem now gives genus zero and at most two geometric points missing from the smooth projective model. The nonconstant unit $f$ needs a zero and a pole, so exactly two points are missing. [Bilu, §5.1, Siegel's theorem for $S$-integral points](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=21)

After a finite extension and a choice of parameter $u$, the normalized affine curve is $\mathbf G_m$ and $f=\lambda u^h$ with $h\ge1$ and $\lambda\ne0$. In the Laurent polynomial ring,
$$
 M(u)Z(u)^2=1+\lambda u^h.
$$
The right side has only simple zeros in characteristic zero. It follows that $Z(u)$ is a unit of the Laurent polynomial ring, hence $Z(u)=d u^t$, with $d\ne0$ and $t\ne0$ since $Z$ is nonconstant. At a fixed place above $q$, evaluation gives $h v(u)=2b\,v(q)+O(1)$ and $v(z)=v(d)+t v(u)$. This contradicts $v(z)=0$ for large $b$. Thus every fixed nonzero polynomial relation contains only finitely many rows. In particular a fixed $m$ occurs only finitely often.

## The endpoint near $|z|=x$

If $e=0$, compactness of $\mathbf Z_q^\times$ and continuity of $\Psi$ give the asserted bound. Assume $e>0$, set $r=\deg\Psi$, and choose $\lambda$ with
$$
 \theta_0(1-\theta_0)<\lambda<\theta_0(1-\theta_0)+\varepsilon/e.
$$
Fix $\theta_*\in(\theta_0,1)$ close enough to $1$ that $2r(1-\theta_*)<\min(2,\lambda)$. Write $\theta=\log|z|/\log x$. For $\theta\ge\theta_*$, use the integer polynomial $R(M)=\operatorname{Res}_T(\Psi(T),MT^2-1)$. It is nonzero and has degree at most $r$ by the product over the roots of $\Psi$. The resultant identity evaluated at $T=z$ shows that
$$
 q^{\min(v_q(\Psi(z)),2b)}\mid R(m).
$$
Finitely many $m$ can give $R(m)=0$, and the fixed-curve argument covers each of them. For the other $m$, one has
$$
 0<|R(m)|\ll_\Psi (1+m)^r\ll_{c,\Psi} x^{2r(1-\theta_*)}.
$$
For large $b$ this is less than $x^2$, hence $v_q(\Psi(z))<2b$ and $q^{v_q(\Psi(z))}\ll x^\lambda$. This handles even $\theta>1$ when the fixed coefficient $c$ allows it.

## Local approximation on the remaining intervals

Choose disjoint $q$-adic neighborhoods of the finitely many unit roots $\rho\in\mathbf Z_q^\times$ so small that throughout each one
$$
 |\Psi(z)|_q\asymp_\Psi |z-\rho|_q^{e_\rho},
$$
where $e_\rho$ is the multiplicity. This follows by factoring out $(T-\rho)^{e_\rho}$ over $\mathbf Q_q$ and using continuity of the remaining nonzero factor. On the compact complement, $|\Psi(z)|_q$ is bounded below. It suffices to show that for each fixed $\rho$ there are only finitely many rows with $\theta\in[\theta_0,\theta_*]$ and $|z-\rho|_q\le x^{-\lambda}$. All these roots are algebraic over $\mathbf Q$.

Cover $[\theta_0,\theta_*]$ by finitely many intervals $[u,v]$ satisfying $v(1-u)<\lambda$. Such a cover exists because $t(1-t)\le\theta_0(1-\theta_0)$ throughout the interval, with a uniform positive margin to $\lambda$. Fix one interval and a large positive integer $W$. Write
$$
 w(i,j)=vi+2(1-u)j,\qquad
 \mathcal T_W=\{(i,j)\in\mathbf Z_{\ge0}^2:w(i,j)\le W\},\qquad D=|\mathcal T_W|.
$$
The vector $X=(z^im^j)_{(i,j)\in\mathcal T_W}$ is integral. At infinity use its $D$ coordinate forms. Each coordinate has size $O_{c,W}(x^{w(i,j)})$, because $m\le(1+c^2)x^{2(1-u)}$ on this interval. The lattice triangle gives
$$
 D=\frac{W^2}{4v(1-u)}+O(W),\qquad
 \sum_{\mathcal T_W}w(i,j)=\tfrac23 DW+O(W^2).
$$
Indeed, the count at weight $y$ differs from its triangle area by $O(y+1)$, by summing horizontal slices. Integrating that count from $0$ to $W$ gives the weight sum by subtraction from $WD$.

At $q$, identify the forms in the coordinates of $X$ with the space of polynomials $F(Z,M)$ supported on $\mathcal T_W$, over $\mathbf Q(\rho)$ with its chosen $q$-adic embedding. Put $J=\max_{\mathcal T_W} j$ and take the polynomial
$$
 G_F(H,V)=(\rho+H)^{2J}F\bigl(\rho+H,(1+V)/(\rho+H)^2\bigr).
$$
For integer $h\ge1$, let $V_h$ be the subspace on which every coefficient of $H^aV^s$ with $\lambda a+2s<h$ vanishes. These are linear conditions with algebraic coefficients. Counting the indicated lattice points gives
$$
 \operatorname{codim} V_h\le \frac{h^2}{4\lambda}+O(h+1).
$$
On a row with $|z-\rho|_q\le x^{-\lambda}$, substitute $H=z-\rho$ and $V=mz^2-1=c^2x^2$. Since $|V|_q=x^{-2}$ and $|z|_q=1$, each fixed $F\in V_h$ satisfies $|F(z,m)|_q\ll_F x^{-h}$.

Use a basis adapted to the nested spaces $V_1,\ldots,V_L$, where $L=\lfloor\sqrt{4\lambda D}\rfloor$. Such a basis is obtained by successive extension from $V_L$ back to the full space. The sum of the guaranteed integer orders of its elements is $\sum_{h=1}^L\dim V_h$, since each element counts once at each level it meets. Thus this sum is at least
$$
 LD-\frac{1}{4\lambda}\sum_{h=1}^L h^2-O(L^2)
 =\tfrac23 D\sqrt{4\lambda D}-O(D).
$$
As $W$ grows, $\sqrt{4\lambda D}/W\to\sqrt{\lambda/[v(1-u)]}>1$. Fix $W$ large enough that the last lower bound exceeds the archimedean weight sum by some $\kappa>0$. The coordinate forms at infinity and the resulting independent algebraic forms at $q$ then have total product $O(x^{-\kappa})$. The constant is fixed before $b$ varies. Since $\|X\|_\infty\ll x^W$, for all large $b$ the product is at most $\|X\|_\infty^{-\kappa/(2W)}$.

Schlickewei's Subspace Theorem over $\mathbf Q$ with algebraic local coefficients now puts these integer vectors in finitely many proper rational linear subspaces. Each supplies a nonzero rational polynomial in the distinct monomials $Z^iM^j$. The fixed-curve result excludes an unbounded sequence in any one of them. This proves the claimed root estimate on each interval. Substituting it into the local factorization gives $q^{v_q(\Psi(z))}\ll x^{e\lambda}$, and the choice of $\lambda$ proves the theorem. [Bilu, Theorem 2.3, the $p$-adic Subspace Theorem](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5)

For a finite check of the weight calculation, take $W=100$, $u=3/4$, $v=19/25$, and $\lambda=1/5$. There are 13,326 monomials and 103 levels. Their guaranteed total order exceeds the archimedean weight by 11,691.12. [Exact integer calculation](../scripts/gaussian_prime_square.py)
