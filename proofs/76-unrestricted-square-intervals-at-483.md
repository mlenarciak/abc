# Intervals for unrestricted square divisibility at exponent 483

Let $F=1+169\cdot29^{966}$, $Q=F/(50\cdot6{,}358{,}997)$ and $B=1+\lfloor29^{1449/4}\rfloor$. Every prime $p$ with $p^2\mid F$ and $p^4\ge29^{1449}$ lies in a degree-8191 centered-interval cover of approximately $1.828\cdot10^{128}$ intervals. The construction only assumes that the cofactor $c=Q/p^2$ is a positive integer. The exact sufficient count is

```
182797321658375911026633402803102567860365439013703117715603086296543748045734119381146829378744038215474087148296713783989777149
```

Indeed $p\ge B>50\cdot6{,}358{,}997$, so $p^2\mid Q$. Write $Q=du^2$ with $d$ squarefree. The kernel certificate gives $d>3\cdot10^{18}$, and $c=d(u/p)^2\ge d$. Setting $C_0=3\cdot10^{18}+1$ and $K=\lfloor Q/B^2\rfloor$ gives the closed integer envelope

$$
 C_0\le c\le K,\qquad
 \left\lceil\sqrt{Q/K}\right\rceil \le p\le
 \left\lfloor\sqrt{Q/C_0}\right\rfloor.
$$

The lower and upper $p$ endpoints have 530 and 694 digits respectively. Both endpoints are included in the computation. [Squarefree-kernel certificate](70-the-exact-squarefree-kernel-at-483.md) · [Benchmark size criterion](64-the-second-period-nine-trace.md#what-is-known-about-the-unrestricted-integer-at-483)

Harvey and Hittmeir give a deterministic interval algorithm for arbitrary $r$-power divisors, including composite bases, with a complexity analysis. The certificate below counts intervals for the exact range of this particular integer using its admissible residue classes. [Harvey and Hittmeir, Theorem 2.1 and §3](https://arxiv.org/abs/2202.12401)

## An auxiliary polynomial for each interval

Use $z=p$, so $c=Q/z^2$. For the Laurent degree $e$ choose $(a,b)=(0,e)$ when $e\ge0$, and $(a,b)=(\lceil-e/2\rceil,e\bmod 2)$ when $e<0$. Then $c^ap^b=Q^az^e$. On $z=z_0+hw$, with $|w|\le1$, multiply each monomial by $(z/z_0)^L$. The degrees $-L\le e\le D-L$ give a basis of polynomials in $w$ with degrees $0$ through $D$. Writing $n=D+1$, its monomial-coordinate determinant is

$$
 h^{Dn/2} Q^{A_L} z_0^{-Ln},\qquad
 A_L=\sum_{j=1}^L\lceil j/2\rceil=\left\lfloor (L+1)^2/4\right\rfloor.
$$

On a block with left endpoint $s$, the verifier certifies $n^2\alpha^D h^{2D}Q^{4A_L/n}<s^{4L}$ with $\alpha=10000/7299$. These are PARI's reduction parameters $(\eta,\delta)=(0.51,0.99)$. After lattice reduction the resulting nonzero polynomial is strictly smaller in absolute value than $(z/z_0)^L$ on the tested interval, while its value at a solution is an integer multiple of $(z/z_0)^L$. Thus every possible $p$ in that interval gives a root. [Short-vector and Chebyshev bound](74-chebyshev-intervals-at-483.md)

For each odd auxiliary prime $\ell$ the checker verifies $\ell\nmid Q$. The allowed $c$ residues lie in $Q(\mathbf F_\ell^\times)^2$, of size $(\ell-1)/2$. The $p$ coordinate can be any of the $\ell-1$ units in this local test, since $c\equiv Qp^{-2}\pmod\ell$. At 2, $c\equiv5\pmod8$, and $p\equiv1\pmod4$ because it divides $(13\cdot29^{483})^2+1$.

Use the monic degree-$k$ polynomials from the integer-valued shift construction for these residue sets and divide by their proven fixed divisors. Keep $-8\le e\le5$ unchanged. For $e>5$ replace $p^e$ by the degree-$e$ polynomial in $p$. Its lower Laurent degrees lie in $[0,e-1]$. For $e<-8$ replace $c^ap^b$ by $p^b$ times the degree-$a$ polynomial in $c$. Its lower powers of $c$ have Laurent degrees from $e+2$ through $b\le1$. In order outward from the central degrees the change is triangular. Its diagonal gives the product of reciprocal fixed divisors, while every new generator retains the integer-value property at an actual solution. Chebyshev coordinates give the further determinant divisor $2^{D(D-1)/2}$. [Fixed divisors and CRT construction](75-integer-valued-shifts-at-483.md)

The replay uses 620 contiguous blocks. Their shifts range from 6182 through 8069, and their certified half-width multipliers range from $25611/64$ through $606831/64$. It compares all determinant and endpoint inequalities with integers. The stated count is about 404.46 times smaller than the monomial count with the same blocks. These intervals have not been solved. The calculation leaves open whether the actual $F$ has a qualifying prime square and gives no lower bound for other algorithms. [Executable certificate](../scripts/benchmark_483_unrestricted_intervals.py)
