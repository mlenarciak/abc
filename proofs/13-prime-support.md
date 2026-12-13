# A fixed Chebotarev set containing the moving prime support

Let $b=227+256j$ with $j≥0$, $x=29^b$, and $1+169x^2=2dY^2$ with $d$ odd and squarefree. Put $C=13\cdot29^{227}$. Every prime of $d$ belongs to a fixed Frobenius set of density $10923/65536$. This yields the unconditional bound
$$
\frac{\varphi(d)}d\gg (\log\log(3d))^{-10923/65536}.
$$
Among unramified primes, this is the exact density of primes for which $C^2 X^{512}+1$ has a root. The benchmark uses only $X=29^j$. The density of the primes actually occurring in its squarefree kernels is undetermined. Imposing the progression’s cubic residuacity condition lowers the containing density to $3641/24576$. [Refined test and endpoint](16-benchmark-prime-orders.md)

## Field and fixed-point calculation

Take a primitive 1024th root of unity ζ and α with α²⁵⁶=C. All primes of $K=\mathbf Q(ζ)$ over 13 are unramified, so $C$ has valuation one there. Eisenstein thus gives $[K(α):K]=256$. The field $L=K(α)$ is normal and ramifies only over 2, 13 and 29. Each automorphism is uniquely a pair $(a,h)$, with a odd modulo 1024 and h modulo 256, acting by $ζ\mapsto ζ^a$ and $α\mapsto ζ^{4h}α$. Every such pair occurs by the field degree. The product is $(a,h)(a',h')=(aa',h+ah')$.

The 512 distinct roots are $α^{-1}ζ^t$ for t odd modulo 1024. The action fixes such a root exactly when $(a-1)t\equiv4h\pmod {1024}$. At any prime outside 2, 13, 29 the reduction is separable, so **at least one root is fixed by Frobenius** precisely when the polynomial has a root in the prime field. The three ramified candidates are coprime to $d$. The fixed-point property is conjugacy invariant.

For uniform odd a let k be the valuation of a−1 capped at 10 (including a=1 in the last bin). For k=1 no h works. For 2≤k≤8 the fractions of all a in the bin and of h allowed in that bin are respectively $2^{-k}$ and $2^{1-k}$: the valuation of 4h must equal k. For k=9 the only allowed h is 128, and for k=10 it is zero. Those two bins together have fraction $1/256$ of the a. Chebotarev gives density
$$
\delta=\sum_{k=2}^8\frac{2}{4^k}+\frac1{65536}
=\frac{21846}{131072}=\frac{10923}{65536}.
$$

## Euler product and endpoint

The Mertens theorem for each conjugacy class, multiplied over this fixed union of classes, gives a product of $1-1/p$ through y asymptotic to a positive constant times $(\log y)^{-\delta}$. Taking $y=\log(3d)$ for sufficiently large d, the omitted primes dividing d satisfy $\sum_{p\mid d,\ p>y}1/p\le \log(d)/(y\log y)$. This proves the claimed bound, with small d absorbed into the constant. The fixed-field estimate is unconditional. Products of all primes of this Frobenius set up to y show the exponent is optimal for numbers restricted only by membership in the set. [Arango-Piñeros, Keliher and Keyes, Theorem A](https://arxiv.org/pdf/2103.14747#page=3)

Write $\delta_{377,256d^2}$ for the polarization scalar of the optimal elliptic quotient, whose polarization isogeny has degree $\delta_{377,256d^2}^2$. Use $N=96512d^2$, the period lower bound $P\gg d^2(\varphi(d)/d)/\log(2d)$, the inverse area of the optimal twisted curve $\gg xd^{3/2}/\log(2x)$, and the stripping ratio at most 16b. The [elliptic estimates and component ratio](09-quartic-twist-and-bennett-skinner-frey.md) give, for $x\gg d^2$,
$$
\delta_{377,256d^2}\gg
\frac{N^{11/4}}{(\log N)^3(\log\log N)^{10923/65536}}.
$$
Here $x/(\log(2x))^2$ is increasing for sufficiently large $x$, so its value is bounded below using $x\gg d^2$. A uniform upper bound that is little-o of the displayed expression would prove finiteness of the exceptional indices. For the unstripped degree the corresponding sufficient test has $(\log N)^2$ in the denominator, since its lower bound uses $x/\log(2x)$ before removing the factor $b$. These estimates are inputs to this method. The proof in [Note 00](00-effective-abc.md) avoids both of them.

Lean proves the odd-multiplier congruence criterion and checks the ten bins, their weighted sum and the reduced density. The independent Python script enumerates all group elements. It also checks the fixed-point predicate independently against literal polynomial root searches over prime fields. In that check, for a primitive root g and $C=g^c$, the condition is the solvability of $512j\equiv(p-1)/2-2c\pmod{p-1}$, equivalently $4c\equiv(p-1)t\pmod{1024}$ for odd t. This tests the predicate without selecting a distinguished Frobenius representative. [Lean count and congruence criterion](../lean/PrimeSupport.lean) · [Exact group and prime-field checks](../scripts/prime_support.py)
