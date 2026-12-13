# The 29-part of an exceptional prime’s two neighbors

Let \(b=227+256j\) with \(j\ge0\), \(x=29^b\), and \(U=13x\). Suppose a prime \(p\) satisfies \(p^2\mid U^2+1\) and \(p^4\ge x^3\). Then

\[
4v_{29}(p-1)\le b+1,\qquad 4v_{29}(p+1)\le b+1.
\]

Thus the 29-part of either neighbor is at most \((29x)^{1/4}\). The theorem applies to each hypothetical exception, including the first index. Lean proves the entire cutoff from the square-divisibility and size conditions for any integer \(p\). [Note 00](00-effective-abc.md) gives finiteness without a condition on the moving prime. [Lean theorem](../lean/MovingQuarterBound.lean) · [Benchmark and first-hit reformulation](18-first-square-hit.md)

## The polynomial bound

The following argument works for every \(b\ge20\) and gives \(4v_{29}(p\pm1)\le b+2\). Write \(m=(169x^2+1)/p^2\). The numerator is \(2\bmod8\), so \(p\) is odd and \(m\) is positive and even. Also \(p\ne29\). Fix \(\sigma\in\{1,-1\}\), put \(z=\sigma p\) and \(v=v_{29}(p-\sigma)=v_{29}(z-1)\). For \(t=29^{\min(b,v)}\) the identity \(z^2m=169x^2+1\) gives \(m\equiv1\bmod t\). Hence \(t\le m-1\).

If \(p>14x^{7/8}\), then \(m<170x^2/(196x^{7/4})<x^{1/4}\). In this range \(t<x^{1/4}<29^b\) and \(29^{4v}<x\).

For \(x^{3/4}\le p\le14x^{7/8}\), take

\[
P(z,m)=-m^3-112m^2z+28m^2-224mz+210m+7z^2-48z+140.
\]

On substituting \(m=z^{-2}\), multiplication by \(z^6\) gives \((z-1)^7(7z+1)\). Since \(m-z^{-2}=169x^2/z^2\) in \(\mathbf Z_{29}\), it follows that \(29^{\min(7v,2b)}\mid P(z,m)\). The integer \(P(z,m)\) is odd for either sign of \(z\), so it is nonzero. The polynomial identity and its divisibility consequence also hold integrally. [Lean proof](../lean/MovingPrimeQuarter.lean)

Here \(m\le170 x^{1/2}\), \(m^2p\le170^2x^4/p^3\le170^2x^{7/4}\) and \(mp\le170x^{5/4}\). Taking absolute values term by term gives

\[
 |P|\le \bigl(170^3+140\cdot170^2+434\cdot170+7\cdot14^2+48\cdot14+140\bigr)x^{7/4}
 =9{,}034{,}964 x^{7/4}.
\]

As \(x^{1/4}\ge29^5>10^7\), we have \(0<|P|<x^2\). Therefore \(7v<2b\) and \(29^{7v}\le |P|<10^7 x^{7/4}\). Raising to \(4/7\) gives \(29^{4v}<10^4x<29^{b+3}\). On the benchmark \(b\equiv3\bmod4\), so \(4v\le b+1\).

There is a consequence for the quadratic field itself. Write \(U^2+1=DY^2\) with \(D\) squarefree. If \(Y^4\ge x^3\), apply the integer theorem with \(Y\) as the square divisor. Since 29 is odd, at most one of \(Y-1,Y+1\) has positive 29-adic valuation. Hence \(v_{29}(Y^2-1)\le(b+1)/4<2b\). Now
\[
(D-1)Y^2=169x^2-(Y^2-1),\qquad 29\nmid Y ,
\]
so \(v_{29}(D-1)=v_{29}(Y^2-1)\). In particular **\(4v_{29}(D-1)\le b+1\)** on every exceptional row. This also applies when the square divisor \(Y\) reaches the threshold through several of its prime factors. The Lean theorem proves the bound for any integer cofactor \(D\) in such a factorization. [Kernel theorem](../lean/MovingQuarterBound.lean)

## The class group at the exceptional prime

Write \(U^2+1=DY^2\) with \(D\) squarefree, \(K=\mathbf Q(\sqrt D)\), and \(\varepsilon=U+Y\sqrt D\). This is the fundamental unit of norm \(-1\). On the benchmark \(x^{1/4}>170\), so \(p^3\ge x^{9/4}>169x^2+1\). It follows that \(p\parallel Y\), \(p\nmid 2D\), and \(p\equiv1\bmod4\). Write \(\delta=(D/p)\). [Fundamental-unit theorem](12-supported-pell-units.md)

For \(\mathcal O_n=\mathbf Z+p^n\mathcal O_K\) the natural maps \(\operatorname{Pic}(\mathcal O_{n+1})\to\operatorname{Pic}(\mathcal O_n)\) are isomorphisms for all \(n\ge1\). Their common order is \(h_K(p-\delta)\), where \(h_K\) is the ordinary class number. Indeed, \(\varepsilon/\bar\varepsilon-1=2Y\sqrt D/\bar\varepsilon\) has valuation one at every place above \(p\). For any positive integer \(k\), odd-prime lifting gives \(v_w(\varepsilon^k-\bar\varepsilon^k)=1+v_p(k)\). Since \(p\nmid2D\), membership in \(\mathcal O_n\) is equivalent to divisibility of this difference by \(p^n\) locally above \(p\). Thus the unit index is \(p^{n-1}\). The ordinary quadratic order class-number formula gives the order above and extension of ideals supplies the surjections. At level one all global units reduce to scalars, so the kernel over \(\operatorname{Pic}(\mathcal O_K)\) is the cyclic group \((\mathcal O_K/p)^\times/\mathbf F_p^\times\). The quarter bound applies to the 29-part of precisely this kernel. [Order class-number formula, p. 2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/DF4BDA3D58001B10F811ED8E4ECCA069/S0017089599970799a.pdf/cyclic_subgroups_of_ideal_class_groups_in_real_quadratic_orders.pdf#page=2) · [Kopp and Lagarias, Theorem 6.5](https://arxiv.org/pdf/2212.09177)

Let \(H_p\) be the ordinary ring class field of \(\mathcal O_1\) and \(R_k\) the ordinary ray class field of modulus \(29^k\mathcal O_K\). Then \(H_p\cap R_k\) is the ordinary Hilbert class field of \(K\). Both contain that field. Their intersection is unramified at every finite prime by the disjoint conductors and is split at the real places. In addition, at every \(w\mid p\), the residue \(U\) has order four and \(\varepsilon\equiv U\bmod w\). For every \(r\ge1\), \(U\) is a simple root of \(X^{29^r}-\varepsilon\bmod w\). Hensel's lemma gives a \(29^r\)-th root of \(\varepsilon\) in \(K_w\) for every \(r\). Thus the large ring class factor and the 29-adic regulator have trivial relative intersection in these towers, and the Kummer class of this unit is locally trivial at \(p\). [Kopp and Lagarias, Theorems 6.5 and 7.2](https://arxiv.org/pdf/2212.09177)

The two prime ideals above a split \(p\) can nevertheless have different Frobenius classes in the 29-ray tower. There is an explicit test at \(b=3,\ p=5,\ D=160840226\). This row lies outside the progression, \(Y=25\), and 5 falls below the size threshold. The 29-part of the conductor-five ring class kernel is trivial because 5 splits and every unit reduces to a scalar. The difference of the two prime Frobenius classes in the 29-ray tower has 29-primary order \(841\).

Indeed take \(\alpha=A+B\sqrt D\) with \(A=12663499616035272674404175466961\), \(B=892270756106217507031153536\). Its norm is \(5^{88}\) and \(5\nmid B\), so its ideal is the 88th power of one of the two primes over 5. Modulo 841 the square roots of \(D\) are 370 and 471. For these two embeddings, \((\alpha/\bar\alpha)^{28}\) gives 407 and 436, respectively. Both differ from one by an element of valuation exactly one. Thus its anti-invariant principal-unit logarithm generates the local anti-invariant line after division by 29. The fundamental unit generates the subgroup with unnormalized logarithm of valuation three. The quotient has order \(29^2\), and \(88\cdot28\) is prime to 29. This gives the asserted order for the 29-primary component of the prime-ideal difference. It rules out transferring a bound from the first ring class kernel to this Frobenius difference solely from splitting and \(p\mid Y\). [Local logarithms and certified class number](40-first-mirror-depth.md) · [Integer and residue checks](../scripts/moving_ring.gp)

## The regulator threshold

Put \(f=4D\), let \(T\) be the torsion subgroup of the maximal abelian 29-ramified pro-29 Galois group of \(K\), and let \(h_{29}\) be the 29-part of \(h_K\). In the ray-class exact sequence the principal local units give two copies of \(29\mathbf Z_{29}\), since 29 splits. The two logarithms of \(\varepsilon\) are opposite and have valuation \(b\) by \(\varepsilon^2-1=2U\varepsilon\). Conjugation acts by inversion on the ordinary 29-class group. Projecting the ray sequence to its two eigenspaces therefore gives a free plus part and a minus part extending the ordinary 29-class group by a cyclic group of order \(29^{b-1}\). In particular \(|T|/h_{29}=29^{b-1}=x/29\), including when \(29\mid h_K\). [Gras, equations (2.8)–(2.10)](https://arxiv.org/pdf/1801.04214#page=6)

Write \(Y=p s\). Squaring the defining equation and using \(p^4\ge x^3\) gives \(f^2 x^3s^4\le16(169x^2+1)^2\). Hence on an exceptional row,

\[
 \frac{|T|}{h_{29}f^2}\ \ge\ \frac{s^4}{464(169+x^{-2})^2}.
\]

A limsup of the left side strictly below \(1/13{,}252{,}304\) along the benchmark family would prove finiteness. In particular \(|T|/h_{29}=o(f^2)\) would suffice. Bounded \(f\) yields only finitely many \(b\) because the fundamental unit determines \(U\). An upper bound for \(|T|/h_{29}\) independent of \(x\) remains open. The quarter bound concerns \(p-\delta\); the Hilbert intersection above gives the obstruction to using it as that regulator bound. [Lean threshold comparison](../lean/ReducedRegulatorThreshold.lean) · [Gras, Conjecture 7.2, for the stronger prediction over totally real fields](https://arxiv.org/pdf/1801.04214#page=26)

The replay checks the polynomial, the constants, and four ordinary square hits on the progression. Two hits have the same root \(U\bmod509^2\) and opposite splitting signs. All four primes in these controls fall below the benchmark size threshold. Separate real quadratic fields of radicands 74 and 458 give ordinary class numbers \(2,8,8,8\) and \(2,12,12,12\) at conductors \(1,5,25,125\), respectively. [PARI/GP replay](../scripts/moving_ring.gp)
