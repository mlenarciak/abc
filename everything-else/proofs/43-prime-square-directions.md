# Small residues modulo the prime square and the first Gaussian multiplier

Let $j\ge0$, $b=227+256j$, $x=29^b$, and $U=13x$. Throughout, $p$ is a prime satisfying $p^2\mid U^2+1$ and $p^4\ge x^3$. For a finite set $S$ of primes containing 13 and 29, write $t_{\rm out}$ for the largest positive divisor of $|t|$ coprime to every member of $S$, for $t\ne0$. All statements involving “sufficiently large” allow the cutoff to depend on $S$ and the displayed fixed exponents. The cutoff from the Subspace Theorem is ineffective. [Benchmark and first-hit criterion](18-first-square-hit.md)

**The prime-square congruence.** Fix $C,\epsilon>0$. For all sufficiently large exceptional $p$, suppose $0<|n|,|d|\le p^C$, $p\nmid nd$, and $n\equiv d\bmod p^2$. Then
$$
 (nd)_{\rm out}>p^{4/3-\epsilon}
 \qquad\text{or}\qquad
 \frac nd=(-U^2)^e\quad(e\in\mathbf Z).
$$
The two alternatives may overlap. The geometric-series construction is due to Neon. The proof below applies the Subspace Theorem before dividing the two coordinates by a common factor. [Schlickewei's theorem in Bilu, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5)

**The first Gaussian multiplier.** Choose the Gaussian prime $\pi$ above $p$ dividing $U+i$. For $\alpha\in\mathbf Z[i]$ with coprime real and imaginary parts, $p\nmid\mathrm N\alpha$, and $1\le\mathrm N\alpha\le p^C$, put $X+iY=\alpha\pi^2$. If $(XY)_{\rm out}\le p^{4/3-\epsilon}$, then, up to multiplication by $1,-1,i,-i$,
$$
  \alpha\pi^2=U^h+(-1)^{(h-1)/2}i
  \qquad(h\ge1\text{ odd}).
$$
Every such listed point has $(XY)_{\rm out}=1$. The least norm of a multiplier giving a listed point is exactly
$$
 m=\frac{U^2+1}{p^2}.
$$
The unique multiplier at that norm, up to the four units, is $(U+i)/\pi^2$. If the chosen search range ends below $m$, every multiplier in range satisfies the strict cofactor bound. In particular $\alpha=1$ gives $\big(2rs(r-s)(r+s)\big)_{\rm out}>p^{4/3-\epsilon}$ for $\pi=r+is$, since $m\ge2$. Enlarging $S$ to include 2 shows the same bound for the product without its factor of 2. As $|2rs|,|r^2-s^2|\le p$, each of these two numbers has outside part greater than $p^{1/3-\epsilon}$.

## Proof of the prime-square congruence

Write $A=U^2,\ Q=p^2,\ m=(A+1)/Q$. The odd prime $p$ divides neither 13 nor 29. Also $m$ is even and $2p^2-1\le A\le169p^{8/3}$. Consider an infinite counterexample sequence, with $p$ tending to infinity. We may assume $n\ne d$ and $0<\epsilon<4/3$, since a smaller positive $\epsilon$ implies the result for a larger one. Put $u=(n-d)/Q$, $W=\max(|n|,|d|)$, and $B=(nd)_{\rm out}\le p^{4/3-\epsilon}$.

For fixed $k\ge2$, form the integer vector
$$
  \mathbf z=(u A^k,\ (mn A^j)_{0\le j<k},\ (md A^j)_{0\le j<k}).
$$
Use the coordinate forms at all finite places in $S$. At infinity keep all coordinates except the first, which is replaced by the first coordinate minus the alternating sum of the differences of the two blocks, with coefficient $(-1)^{k-1-j}$ on the $j$th difference. This replacement has determinant one. Since $m(n-d)=(A+1)u$, the new value is $(-1)^k u$. Multiplying all the local absolute values gives **exactly**
$$
 P=\frac{u_{\rm out}}{A^k}\,(m_{\rm out}^2 B)^k
 \ \le\ \frac{2W}{Q}
          \left(\frac{(A+1)^2 B}{A Q^2}\right)^k .
$$
The expression in parentheses is $O(p^{-\epsilon})$. Choose $k$ so $k\epsilon>C+1$. For this fixed $k$, $\|\mathbf z\|_\infty$ grows at most as a fixed power of $p$ and tends to infinity. It follows that $P<\|\mathbf z\|_\infty^{-\eta}$ for some fixed $\eta>0$ on the tail. Schlickewei's theorem gives a fixed nonzero rational linear relation on an infinite subsequence. [Subspace Theorem, unnormalized form, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5) · [Lean geometric-series and polynomial identities](../lean/PrimeSquareRelations.lean)

The relation is $c u A^k +m n F(A)+m d G(A)=0$, with $\deg F,\deg G<k$. Multiply by $(A+1)/m$ and substitute for $u$. The coefficient polynomials of $n,d$ are
$$
  cT^k+(T+1)F(T),\qquad -cT^k+(T+1)G(T).
$$
They cannot both vanish identically, by evaluation at $-1$ and then cancellation of $T+1$. Neither can vanish alone on the infinite sequence. Removing their polynomial gcd gives coprime rational polynomials, which we can scale to integer polynomials $P_1,P_2$ satisfying $P_1(A)n+P_2(A)d=0$. A polynomial Bézout identity with a nonzero constant on its right shows $\gcd(P_1(A),P_2(A))=O(1)$. Consequently $B$ bounds the outside part of each polynomial value up to a fixed factor.

For clarity, if $F_0(T)=T^e G_0(T)$ is a fixed integer polynomial with $G_0(0)\ne0$ and $\deg G_0=D\ge1$, then $|F_0(A)|_{\rm out}\ge A^{D-o(1)}$. At each finite $\ell\in S$ factor $G_0$ over an algebraic closure and choose a closest root $\xi_\ell$ to $A$. The $D$th power of the nearest distance is bounded above by $|G_0(A)|_\ell$ times a fixed constant. Apply the same Subspace Theorem to $(A,1)$, with forms $X,Y$ at infinity and $X,X-\xi_\ell Y$ at $\ell$. Their product equals $\prod_{\ell\in S}|A-\xi_\ell|_\ell$, since $A$ is an $S$-unit. There are finitely many root choices, and each proper rational line contains at most one $(A,1)$. Thus $\prod_{\ell\in S}|G_0(A)|_\ell\ge A^{-o(1)}$. The real size of $G_0(A)$ is of order $A^D$, proving the estimate. [Subspace Theorem with algebraic local coefficients, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5)

Here $A>p^2$ for large $p$. A nonmonomial $P_i$ would therefore force $B\ge p^{2-o(1)}$, a contradiction. Thus $n/d=c_1 A^e/c_2$ for fixed coprime nonzero integers $c_1,c_2$ and an integer $e$. Because $A\equiv-1\bmod Q$ and $p\nmid ndA$, the congruence forces $Q\mid c_1(-1)^e-c_2$. Letting $p$ grow gives $c_1/c_2=(-1)^e$. This is the claimed classification.

## Consequences for small residues and Gaussian factors

For $0<\epsilon<2/3$ set $R=p^{2/3-\epsilon}$. Among integers $R<n\le p^C$ with $n_{\rm out}\le R$ and distance at most $R$ to a multiple of $p^2$, the complete list is $n=tU^{2h}$, with $1\le t\le R,\ h\ge1$, subject to the same height limit. Indeed, $p\notin S$ for large $p$, so $p\mid n$ is impossible. A least residue $d$ has $0<|d|\le R<p$. Apply the congruence theorem to $n,d$, with $B\le R^2$, and use $n>|d|$. The converse follows from $U^2\equiv-1\bmod p^2$. In particular $(p^2\pm1)_{\rm out}>p^{4/3-\epsilon}$, since $p^2+1<U^2$ for large $p$. Factoring $p^2-1$ gives $(p\pm1)_{\rm out}>p^{1/3-\epsilon}$ after absorbing the fixed factor with a smaller exponent loss. The same theorem applies to coprime positive $a+b=p^2$ using $n=a,d=-b$, since both terms are smaller than $U^2$.

Exactly one prime above $p$ divides $U+i$, since the two conjugate factors $U\pm i$ have gcd dividing $2i$. Hence $\pi^2\mid U+i$. Modulo $\pi^2$ we have $i=-U$, and $(\pi^2)\cap\mathbf Z=(p^2)$. Thus $X\equiv UY\bmod p^2$. A rational prime dividing both $X,Y$ would divide both coordinates of $\alpha$ if it differed from $p$. At $p$ it would force $\bar\pi\mid\alpha$. Both are excluded. In particular $X,Y\ne0$ and $p\nmid XY$. Their magnitudes are at most $p\sqrt{\mathrm N\alpha}$.

Apply the prime-square congruence to $n=X,d=UY$. The outside product is $(XY)_{\rm out}$. In the power case,
$$
     X/Y=(-1)^e U^{2e+1}.
$$
If $2e+1<0$, rotate by $i$ to replace this ratio by $-Y/X$. Primitivity now fixes the shorter coordinate to $1$ in absolute value, with precisely the listed sign. Conversely, for odd $h$ the displayed Gaussian power vector is divisible by $\pi^2$ because $i\equiv-U$ and $U^2\equiv-1\bmod\pi^2$. Only multipliers satisfying the stated norm and coprimality hypotheses are in scope. Their norms are $(U^{2h}+1)/p^2$, strictly increasing with $h$. For $h=1$, the quotient is primitive and $p\nmid m$, since $p^3>U^2+1$ on this progression. This proves attainment and uniqueness at the first norm. [Exact valuation at an exceptional prime](41-moving-prime-ring-class.md)

There is an effective separation at that norm. Write $\alpha_0=(U+i)/\pi^2$. Let $\mathrm N\alpha=m$, with $\alpha$ outside the four unit multiples of $\alpha_0$. Both coordinates of either multiplier are odd since $m\equiv2\bmod4$. Write $\alpha\bar\alpha_0=l+ik$. Then $l,k$ are even, both are nonzero, and $l^2+k^2=m^2$. Each has absolute value at most $m-2$ and square at least $4(m-1)$. Now $m(X+iY)=(U+i)(l+ik)$ and $U^2=mp^2-1\ge(m-1)p^2$. These identities give
$$
  m\min(|X|,|Y|)\ \ge\ 2p(m-1)-(m-2)=mp+(m-2)(p-1).
$$
For $m>2$, both coordinates exceed $p$ in absolute value. For example, $99+i=(3-7i)(3+2i)^2$; the other primitive orbit at norm 58 gives $(3+7i)(3+2i)^2=-69+71i$, with both coordinates exceeding 13. This example tests the geometry with a different value of $U$. [Lean equal-norm separation](../lean/GaussianEqualNorm.lean) · [Exact arithmetic controls](../scripts/gaussian_prime_square.py)

The first multiplier has outside product one at every actual square hit. The remaining finiteness problem is to rule out infinitely many $b$ for which the quotient $m=(U^2+1)/p^2$ attains this role at an exceptional prime. The fixed-$S$ theorem permits precisely this Gaussian vector.

## Composite square divisors

The same small-residue description holds for $Q=t^2\mid A+1$, where $t\ge x^\theta$ and $1/2<\theta\le1$ is fixed. For $0<\epsilon<2-1/\theta$, take $R=t^{2-1/\theta-\epsilon}$. Then, at sufficiently large $t$, the complete list with $R<n\le t^C,\ n_{\rm out}\le R,\ \operatorname{dist}(n,Q\mathbf Z)\le R$ is $n=sA^h$, with $1\le s\le R,\ h\ge1$ and $sA^h\le t^C$.

Indeed $A\le169t^{2/\theta}$, $A\ge 2t^2-1$ by parity, and $mQ=A+1$. With $0<|d|\le R$, the same raw-vector estimate has $B\le R^2=t^{4-2/\theta-2\epsilon}$, so the expression in parentheses in the product bound is $O(t^{-2\epsilon})$. A nonmonomial polynomial would force $B\ge t^{2-o(1)}$, impossible since $4-2/\theta\le2$. For a monomial relation $n/d=c_1 A^e/c_2$, reducing the original relation gives $Q\mid(c_1(-1)^e-c_2)d$. Since $|d|\le R=o(Q)$, the fixed coefficient must vanish. This order of operations retains prime factors shared by $Q$ and $d$. For instance, $30\equiv5\bmod25$, but dividing by five preserves only a congruence modulo five. Finally, a zero residue would give $n_{\rm out}\ge Q_{\rm out}$. Applying the polynomial estimate above to $A+1$ gives $(A+1)/(A+1)_{\rm out}=A^{o(1)}=t^{o(1)}$. Thus $Q_{\rm out}\ge t^{2-o(1)}>R$, excluding this case. The converse follows directly from $A\equiv-1\bmod Q$.
