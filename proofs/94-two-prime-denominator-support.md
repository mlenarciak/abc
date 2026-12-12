# Fixed-prime examples for the denominator inequality

On the chart in [Note 93](93-two-norms-and-one-denominator.md) take $a,b$ positive and
$$
   t=13^a29^b,\quad F=t^2+1,\quad A=F(F+1),\quad
   G=A^2-6At^2+t^4=(t^4-2)^2.
$$
Here $A$ is even, $t$ is odd, $\gcd(A,t)=1$ and $\operatorname{rad}(t)=377$. Use the smallest possible twist $D=\operatorname{sf}(AG)=\operatorname{sf}(A)$, where $\operatorname{sf}$ is the product of primes occurring to odd valuation. Thus $A/D$ is the largest square dividing $A$.

## Infinitely many examples from 5

**Theorem.** There are infinitely many pairs
$$
 a\equiv1\bmod256,\quad b\equiv227\bmod256,\quad
 a\asymp b\to\infty
$$
with $A/D\gg(\log A)^2$. With $a=1$ there are infinitely many $b\equiv227\bmod256$ with $A/D\gg\log A$. In both cases the stated lower bound follows from powers of 5 dividing $F$. Thus a bound $A\ll D$ fails even with the support of $t$ fixed and even on the benchmark progression. These examples supply no prime meeting the large moving-prime requirement.

For $n\ge1$ let $d=5^{n-1}$. The order of $29^4$ modulo $5^n$ equals $d$, since $29^4\equiv6\bmod25$ and raising a unit congruent to 1 modulo 5 to the fifth power increases the valuation of its difference from 1 by exactly one. This follows by binomial expansion. Hence $29^4$ generates the entire group of units congruent to 1 modulo 5. There is a unique $s_n\bmod d$ satisfying $13^4 29^{4s_n}\equiv1\bmod5^n$.

The lattice
$$
 \Lambda_n=\{(a,b)\in\mathbf Z^2:b\equiv s_n a\pmod d\}
$$
has determinant $d$ and $\Lambda_{n+1}\subseteq\Lambda_n$. For every point of this lattice with $a$ odd, $t^4\equiv1\bmod5^n$ and $t^2\equiv-1\bmod5$, whence $5^n\mid F$ for positive exponents. With the smallest $D$ this gives $A/D\ge5^{2\lfloor n/2\rfloor}\ge d$. For $a=1$, take the simultaneous solution of $b\equiv s_n\bmod d$ and $b\equiv227\bmod256$ in $[d,257d)$. This proves the second claim.

For the first claim, let $\lambda_n$ be the length of a shortest nonzero lattice vector. Pigeonholing the integer points of $[0,\lfloor\sqrt d\rfloor]^2$ by their classes modulo the lattice proves $\lambda_n\le\sqrt{2d}$. We claim
$$
                 \lambda_n\ge\tfrac12\sqrt d
                 \quad\text{for infinitely many }n .
$$
Otherwise, shortest vectors at consecutive large levels have determinant of absolute value less than $\sqrt5\,d/4<d$. This determinant is a multiple of $d$, so all these vectors eventually lie on one fixed line. Write them as $j_n(r,s)$ for a fixed primitive integer vector. The rational number $z=13^{4r}29^{4s}\ne1$ lies in $1+5\mathbf Z_5$, and $z^{j_n}\equiv1\bmod 5^n$. Binomial expansion again gives $v_5(j_n)\ge n-v_5(z-1)$, contradicting $\lambda_n\le\sqrt{2d}$.

At a level satisfying the displayed lower bound extend a shortest vector to a basis, which is possible by primitivity in the lattice. Subtract an integer multiple of the first vector from the second to make the parallel projection at most $\lambda_n/2$ in absolute value. The perpendicular component has length $d/\lambda_n$, so the second vector has length at most $\sqrt{9d/2}$. The required residue classes meet $\Lambda_n$, by the preceding one-exponent construction. Translating one solution by $256\Lambda_n$ preserves the classes. Rounding in this basis places such a translate within $128(\sqrt2+\sqrt{9/2})\sqrt d$ of $(2000\sqrt d,2000\sqrt d)$. Consequently $a,b\asymp\sqrt d$, giving $\log A\asymp\sqrt d$ and the result.

## When the support can vary

Now let $A,t$ vary over the whole chart of Note 93, still requiring $G$ to be a square. No fixed power of $\log A$ suffices for the loss in
$$
                 A\ll D\operatorname{rad}(t)^2\,(\log A)^C.
$$

Here is a direct proof. From a primitive triple $a+b=c$, interchange $a,b$ if necessary to make $b$ odd, and set
$$
  u=c^2-a^2,\quad v=2ca,\quad h=c^2+a^2,\quad
  A=h^2(u^2+2v^2),\quad t=uv,\quad D=u^2+2v^2.
$$
The identities in Note 93 give a point with $G$ a square, $c^8\le A\le32c^8$, and
$$
        \frac{\sqrt{A/D}}{\operatorname{rad}(t)}
              =\frac{h}{\operatorname{rad}(uv)}
                 \ge\frac{c}{4\operatorname{rad}(abc)}.
$$
Replacing $D$ by the smallest allowed twist can only improve this.

Take the first $r$ odd primes and let $P_0$ be their product. For $T=2^m$, among the $(T+1)^r$ products of these primes with exponents between 0 and $T$ two coincide modulo $T^r$. Divide them by their odd gcd and label the resulting integers $a<c$. Then $b=c-a$ is a positive multiple of $T^r$, and
$$
  T^r<c\le P_0^T,\quad
  \operatorname{rad}(abc)\le 2P_0 b/T^r,\quad
  c/\operatorname{rad}(abc)\ge T^r/(2P_0).
$$
The transfer allows the parity exchange **after** forming the triple. Since $\log A\ll_r T$, take $2r>C$ and let $m$ grow.

For a sharper scale, [Bright, introduction and (1.2)](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/new-lower-bound-in-the-abc-conjecture/0D2A89857D86DA3CAE1D41930E408F17) gives infinitely many primitive triples with
$\log(c/\operatorname{rad}(abc))>6.563\sqrt{\log c}/\log\log c$.
Consequently
$$
 \limsup_{A\to\infty}
  \frac{\log\log A}{\sqrt{\log A}}
  \log\!\left(\frac{A}{D\operatorname{rad}(t)^2}\right)
                 \ \ge\ \frac{6.563}{\sqrt2}
$$
on the chart with $G$ a square. The factor $1/\sqrt2$ is $2/\sqrt8$ from squaring the ratio and replacing $\log c$ by $(\log A)/8+O(1)$. This last argument has no restriction to the two denominator primes.

The [arithmetic check](../scripts/fixed_twist_support.py) computes the first 240 slopes, checks the one-exponent CRT solutions and reduced bases, and finds 193 levels satisfying the displayed lower bound on $\lambda_n$. It checks the signed-square identity at four selected points. The infinite assertions here are written proofs.
