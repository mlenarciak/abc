# Squareclasses and common divisors of benchmark rows

Let $F_b=1+169\cdot29^{2b}$ for $b\ge0$, and write $F_b=D_bY_b^2$ with $D_b$ positive and squarefree. The fields $\mathbf Q(\sqrt{D_b})$ are pairwise distinct for all $b$. There is also a gap for relations among several fields. If the product of $r\ge1$ distinct rows is a square, $B$ is their least exponent, and $H$ is the difference between their greatest and least exponents, then
$$
r\text{ is even},\qquad 2B<r(2H+3). \tag{1}
$$
In particular, $t$ exceptional rows in a block $[B,2B]$ generate a compositum of degree at least $2^{c\sqrt t}$ for an absolute $c>0$. A second estimate controls the common divisor of any two rows, including all prime-power multiplicities. Uniformly in $b$, for $h\ge1$,
$$
g(b,h)=\gcd(F_b,F_{b+h})\le377^{2\lfloor\sqrt h\rfloor}+1,
\qquad \sup_{b\ge0}\log g(b,h)=o(\sqrt h). \tag{2}
$$
The first bound in (2) is effective. Both estimates apply on the benchmark progression $b=227+256j$. [Note 00](00-effective-abc.md) proves finiteness of the exceptional rows with unrestricted cofactors. [Distinct fields, Note 12](12-supported-pell-units.md) · [Definition of an exceptional row, Note 18](18-first-square-hit.md)

## A square product forces a large span

Every $F_b$ is $2\bmod 8$, so a square product has an even number $r=2s$ of factors. For its exponents $b_i$, put $T=29^{2B}$, $A_i=169\cdot29^{2(b_i-B)}$ and $A=\max_i A_i=169\cdot29^{2H}$. Then the product is $G(T)$ for the squarefree polynomial $G(X)=\prod_i(1+A_iX)$. Write $\sqrt{G(X)}=\sum_{j\ge0}c_jX^j$ with constant term one, and form
$$
L=4^s,\qquad Q(X)=L\sum_{j=0}^sc_jX^j,\qquad R(X)=Q(X)^2-L^2G(X).
$$

For $n\ge1$, $4^n\binom{1/2}{n}$ is a signed integer equal in absolute value to twice the $(n-1)$st Catalan number. Also $|\binom{1/2}{n}|\le1$. In the product of $2s$ binomial series there are $\binom{2s+j-1}{j}$ contributions to $c_j$. Hence $Q\in\mathbf Z[X]$ and $|[X^j]Q|\le 2^{5s}A^j$ for $0\le j\le s$. The polynomial $R$ is nonzero because $G$ has simple roots. It is divisible by $X^{s+1}$, and for $0\le j\le2s$,
$$
 |[X^j]R|\le \big((s+1)2^{10s}+2^{6s}\big)A^j\le(64A)^{2s}.
$$

Suppose now that $2B\ge 2s(2H+3)$. Since $64\cdot169<29^3$, we get $T>(64A)^{2s}$. If $G(T)=y^2$, choose the sign with $y\equiv1\pmod{29}$. Then $Q(T)+Ly\equiv2L\not\equiv0\pmod{29}$. Factoring $R(T)$ gives $T^{s+1}\mid Q(T)-Ly$. The coefficient bound for $Q$ and $|y|\le(2AT)^s$ give
$$
 |Q(T)-Ly|\le (2^{5s+1}+8^s)A^sT^s<T^{s+1}.
$$
Thus $Q(T)=Ly$ and $R(T)=0$. Removing the largest power of $X$ dividing $R$ gives an integer polynomial with nonzero constant coefficient and integer root $T$. Its constant coefficient must be divisible by $T$, yet its absolute value is at most $(64A)^{2s}<T$. This proves (1).

## How many rows can occupy a given squareclass space?

All rows in $[B,B+H]$ have independent classes in $\mathbf Q^\times/\mathbf Q^{\times2}$ whenever $2B\ge(H+1)(2H+3)$. On a progression of step $a$, replace $H+1$ by $1+\lfloor H/a\rfloor$.

More generally, any squareclass space of dimension $d$ contains $O((d+1)^2)$ rows in $[B,2B]$, with an absolute constant uniform in $B\ge1$. Put $n=d+1$. If $B<4n$, the total number of rows is at most $4n$. Otherwise partition the block into at most $4n+2$ intervals, each containing at most $\lfloor B/(2n)\rfloor$ integer positions. Any $n$ rows in the space give a square relation on some $r\le n$ rows. Within one interval its diameter $H$ would satisfy $r(2H+3)\le B+3n\le2B$, contrary to (1). Thus each interval contributes at most $d$ rows.

At an exceptional row, $p^2\mid F_b$ with $p^4\ge29^{3b}$, so the cofactor $F_b/p^2$ has squareclass $[D_b]$. For $t\ge1$ such rows in a dyadic block their squareclass rank satisfies $d\gg\sqrt t$, and the degree of the multiquadratic compositum is $2^d$. Their squarefree cofactors involve at least $d$ distinct primes. For example, rows having every prime of $D_b$ at most $\sqrt B$ belong to a space of dimension at most $\pi(\sqrt B)$. There are $O(B/\log^2 B)$ such rows in the block for large $B$.

## The common divisor of two rows

Fix $h\ge1$, write $g=g(b,h)$ and let $k=\lfloor\sqrt h\rfloor$. Subtracting $29^{2h}F_b$ from $F_{b+h}$ gives $g=\gcd(F_b,29^{2h}-1)$. In particular $g$ is coprime to $13\cdot29$ and
$$
(-13^2)29^{2b}\equiv1,\qquad 29^{2h}\equiv1\pmod g.
$$
The lattice $\Lambda=\{(r,s)\in\mathbf Z^2:s\equiv br\pmod h\}$ has index $h$. For $w=(r,s)\in\Lambda$, the reduced numerator of $(-13^2)^r29^{2s}-1$ is
$$
N(w)=(-1)^r13^{2r_+}29^{2s_+}-13^{2r_-}29^{2s_-},
\qquad a_+=\max(a,0),\quad a_-=\max(-a,0).
$$
Its denominator is coprime to $g$, so $g\mid N(w)$. When $w\ne0$, its two monomials have different valuations at 13 or 29. Their product in absolute value is at most $377^{2\|w\|_\infty}$, so $0<|N(w)|\le377^{2\|w\|_\infty}+1$. Among the $(k+1)^2>h$ integer points in $[0,k]^2$, two have the same residue $s-br\pmod h$. Their difference proves the effective part of (2).

To prove the second bound, suppose that $\log g\ge\eta\sqrt h$ along some sequence with $h\to\infty$ and fixed $\eta>0$. Let $w_1$ be a shortest nonzero lattice vector in Euclidean length, of length $\lambda$. The numerator estimate gives $\lambda\gg_\eta\sqrt h$, and the preceding pigeonhole argument gives $\lambda\le\sqrt{2h}$. This vector is primitive in $\Lambda$. Extend it to a basis $(w_1,w_2)$ and subtract a multiple of $w_1$ from $w_2$ so that its parallel projection has length at most $\lambda/2$. Its perpendicular projection has length $h/\lambda$ by the determinant formula. Hence $\|w_2\|_2\ll_\eta\sqrt h$.

Write $w_i=(r_i,s_i)$ and $u_i=13^{4r_i}29^{4s_i}$. These positive rational $S$-units, with $S=\{13,29,\infty\}$, are multiplicatively independent by their valuations at 13 and 29. Both satisfy $u_i\equiv1\pmod g$ and have logarithmic height at most $4\log(377)\|w_i\|_\infty\ll_\eta\sqrt h$. For any $\epsilon>0$, the $S$-unit gcd theorem gives
$$
 \log g \le \sum_{p\notin S}\min\{v_p(u_1-1),v_p(u_2-1)\}\log p
 \le \epsilon\max_i h(u_i)
$$
apart from finitely many independent pairs. Here $h(u_i)$ denotes logarithmic height. The prime valuations of each pair recover the two basis vectors and therefore the determinant $\pm h$, so the finite exceptions have bounded $h$. Choosing $\epsilon$ sufficiently small in terms of $\eta$ proves (2). In particular any common divisor $M$ tending to infinity requires $h/(\log M)^2\to\infty$. [Corvaja–Zannier, Proposition 2](https://arxiv.org/pdf/math/0311030#page=7)

Both bounds in (2) also hold for $g=\gcd(169\cdot29^{2b}-e,169\cdot29^{2(b+h)}-f)$ with $e,f\in\{-1,1\}$. Here $29^{2h}\equiv f/e\pmod g$. For $s=br+vh$, replace $(-1)^r$ in $N(w)$ by $e^r(f/e)^v$. The squared units $u_i$ still have residue one.

## Prime factors absent from neighboring rows

Let $H\ge1$ and let $P_{b,H}$ be the product of $F_{b+h}$ over all $0<|h|\le H$ with $b+h\ge0$. The pairwise gcd bound sums uniformly in $b$ to
$$
 \log\gcd(F_b,P_{b,H})=o(H^{3/2})\qquad (H\to\infty).
$$
Indeed $\gcd(n,\prod a_i)\le\prod\gcd(n,a_i)$. For each positive gap $j$ there are at most two terms, and the sum of the uniform $o(\sqrt j)$ bounds over $1\le j\le H$ is $o(H^{3/2})$. Thus even the product of **all** neighboring rows to distance $\lfloor b^{2/3}\rfloor$ captures only $x^{o(1)}$ of $F_b$, where $x=29^b$.

There is a consequence without a power-size assumption on the cofactor. Put $H=\lfloor(\log b)^{2/3}\rfloor$ and let $D_b$ be the squarefree kernel of $F_b$. For any $y=y(b)\to\infty$ with $y=o(\log b\,\log\log\log b)$,
$$
 \prod_{\substack{\ell\mid D_b,\ \ell>y\\ \ell\nmid P_{b,H}}}\ell
 \ \ge\ b^{2-o(1)} .
$$
The single-row prime sieve shows that the product above $y$ before removing shared primes is at least $b^{2-o(1)}$. Removing the neighboring primes costs at most $\gcd(F_b,P_{b,H})=b^{o(1)}$ because $D_b$ is squarefree. On an exceptional row all the surviving primes occur to odd valuation in $(169x^2+1)/p^2$. The conclusion applies even if the identities of those primes change at every row. [Single-row sieve and cofactor mass](48-primes-in-a-single-cofactor.md)

## Arithmetic checks

The progression exponents $3299,3555,3811,4067$ satisfy $2B=6598\ge4(2\cdot768+3)=6156$. The signs of their Legendre symbols at $3,11,19,31$ are respectively $----$, $++--$, $--+-$, $+--+$. Encoding a minus sign as one gives a matrix of rank four over $\mathbf F_2$, independently certifying the four squareclasses. The gcd example $\gcd(F_3,F_{28})=250$ includes a common factor $5^3$. The script checks signed numerators against exact gcds and tests the square-product bound by integer square roots. [Arithmetic replay](../scripts/benchmark_row_gaps.py)
