# The conductor and coefficient sizes of the joint benchmark product

Let $E=B^{(d)}$ have conductor $N=96512d^2$. Use the coprime fundamental discriminants $D_-=m_-<0$ and $D_+=8t$ of Note 28. Write $Q=8t|m_-|$ and $K=\mathbf Q(\sqrt{-Q})$, whose fundamental discriminant is $-Q$. For a squarefree common multiplier $u$ from the split-prime coset of Note 29, put $E_-=E^{(m_-u)}$ and $E_+=E^{(2tu)}$. Their conductor levels are $N m_-^2u^2$ and $N t^2u^2$. [Seed conductors](28-even-benchmark-twists.md) · [Common multipliers](29-split-prime-twists.md)

Carbon and Neon suggested viewing the two central values over this single imaginary quadratic field. Artin formalism gives
$$
 L(E_-,s)L(E_+,s)=L(E_-/K,s).
$$
Indeed, the two twists differ by the character of $K$. Inducing the restriction of the Tate module of $E_-$ back to $\mathbf Q$ gives the direct sum of the two rational representations. At every place this gives the same Euler factor. Induction of the conductor in dimension two consequently gives
$$
 Q^2\,\operatorname{Norm}_{K/\mathbf Q}\mathfrak f(E_-/K)
 = (N m_-^2u^2)(N t^2u^2)
 = \bigl(N(Q/8)u^2\bigr)^2 .
$$
Thus the relative conductor norm is $(Nu^2/8)^2$, while the balanced length in the absolute norm variable is of order $N(Q/8)u^2$. The discriminant of the field carries the odd seed factors removed from the relative conductor. The tensor product of the rational representations is invariant under the common quadratic twist, since its character occurs twice. The direct sum used above retains the common twist. [Conductor induction, §2.3(iii)](https://people.math.osu.edu/cogdell.1/artin-www.pdf#page=15) · [Elliptic base change and twist factorization, p. 10](https://math.berkeley.edu/~fengt/HigherGrossZagier.pdf#page=10) · [Conductor arithmetic in Lean](../lean/RamifiedTwist.lean)

For a good prime $p\nmid QNu$ inert in $K$, write $a_p$ for the ordinary trace on $E$ and $T=p^{-s}$ in arithmetic normalization. The product Euler denominator is
$$
 (1-aT+pT^2)(1+aT+pT^2)=1+(2p-a_p^2)T^2+p^2T^4,
$$
where $a=\pm a_p$. It is independent of the multiplier at these primes and has no coefficient of odd degree. At $b=1$ the field discriminant is $-38728$. For $p=41$ the trace on $E$ is $8$ and that over the residue field of order $41^2$ is $-18$. PARI's number-field Tate algorithm gives relative conductor norm $3711980606427280796652160000$ at $u=1$. The same identity was checked at $u=257$, $373\cdot1637$ and $373\cdot3389$, including a pair that fails the Selmer pairing test. [Exact conductor and coefficient checks](../scripts/benchmark_base_change.gp)

## An absolute-value bound using ideal norms

In unitary normalization write $A(n)$ for the Dirichlet coefficients of the product. If $b(n)$ denotes the coefficient of $\zeta_K(s)^2$, then $|A(n)|\le b(n)$ at every $n$. Over each prime ideal the absolute value of the coefficient at its $j$th power is at most $j+1$, by Hasse at good reduction and the degree at most one Euler factors at bad reduction. Multiplying and collecting all ideals of rational norm $n$ gives the inequality.

For fixed $K$, let $\chi$ be its quadratic character and $l=L(1,\chi)$. The exact leading order of this majorant is
$$
 \sum_{n\le Z}\frac{b(n)}{\sqrt n}=2l^2\sqrt Z\log Z+O_K(\sqrt Z).
$$
To see this, $\zeta_K=\zeta L(\cdot,\chi)$ has coefficients $a(n)=\sum_{d\mid n}\chi(d)$. Splitting the divisor sum at $\sqrt T$ and using bounded partial sums of the fixed nonprincipal character gives $\sum_{n\le T}a(n)=lT+O_K(\sqrt T)$. Convolution of two copies gives $\sum_{n\le T} b(n)=l^2 T\log T+O_K(T)$, by the hyperbola formula and partial summation. A final partial summation gives the displayed expression. The corresponding unrestricted majorant $d_4(n)$ gives order $\sqrt Z(\log Z)^3$.

There is also a uniform upper bound for varying $K$, under Dirichlet GRH:
$$
 \sum_{n\le Z}\frac{|A(n)|}{\sqrt n}
 \ll \sqrt Z\log(2Z)\bigl(\log\log(3Q)\bigr)^2,\qquad Z\ge2.
$$
Here the implied constant is absolute. Indeed, the logarithmic derivative coefficients of $F=\zeta_K^2=\zeta^2 L(\cdot,\chi)^2$ satisfy
$\Lambda_F(p^j)=2(1+\chi(p)^j)\log p\le4\log p$ and are nonnegative. From $b(n)\log n=\sum_{aj=n}b(a)\Lambda_F(j)$, Chebyshev's bound gives for $T\ge4$
$$
 \sum_{T/2<n\le T} b(n)
 \ll \frac{T}{\log T}\sum_{a\le T}\frac{b(a)}a .
$$
The last sum is at most the product of the local factors of $F(1)$ over $p\le T$. Its logarithm is bounded by $2\sum_{p\le T}(1+\chi(p))/p+O(1)$. For clarity, put $Y=\max(3,(\log(3Q))^6)$. For $p\le \min(T,Y)$ the character sum with weight $1/p$ is at most $\log\log Y+O(1)$ by Mertens' estimate. For $Y<p\le T$ partial summation of the Dirichlet GRH estimate $\sum_{p\le v}\chi(p)\log p\ll\sqrt v\log^2(2Qv)$ gives $O(1)$ uniformly, since $(\log(3Q))^2/\sqrt Y\ll1$. Thus the truncated product is $O((\log(2T))^2(\log\log(3Q))^2)$. Sum the dyadic bound with weight $1/\sqrt n$ to obtain the result. [Uniform character estimates, §13.1](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/17.0_pp_419_451_Conditional_estimates.pdf#page=7)

This saves two powers of $\log Z$ for the fixed-field absolute majorant. The positive leading term shows that this majorant itself still grows as $\sqrt Z$ up to logarithms. A conductor-power improvement for the joint benchmark moment would need further information about the elliptic coefficients or their correlation with the prime sums. Neither the absolute-value bound nor the field identity supplies a lower bound for the central product.
