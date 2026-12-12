# Large prime powers on both sides of an actual cofactor prime

Put $K_b=(1+169\cdot29^{2b})/2$ and $R_b=K_b/G_b$, where $G_b$ is respectively $2{,}434{,}270{,}510{,}565$, $158{,}974{,}925$ and $305$ at $b=227,483,739$. **On each of these three rows there is a prime $q$ of odd valuation in $R_b$ for which $q-1$ and $q+1$ both have large prime-power divisors.** More precisely, every $q\mid R_b$ with $q\equiv5\bmod12$ has two distinct primes $\ell_-,\ell_+$ and positive exponents $a,c$ with

$$
\begin{aligned}
  \ell_-&>10{,}000,& \ell_-^a&>1{,}100{,}000,& \ell_-^a&\mid q-1,\\
  \ell_+&>1{,}000,& \ell_+^c&>100{,}000,& \ell_+^c&\mid q+1 .
\end{aligned}
$$

This conclusion about the actual prime factors holds whether or not a size-qualified square divides the row. If such a square $p^2$ exists, the odd-valuation witness $q$ divides its cofactor and differs from $p$, since $v_p(K_b)=2$ and $p>G_b$. [Rational order certificate](77-the-order-at-the-full-cofactor.md)

## The norm-one unit at the same prime

Every prime divisor of $R_b$ is $1\bmod4$, and all three $R_b$ are $5\bmod12$. Thus an odd number of the primes of odd valuation in $R_b$ are $5\bmod12$. For each of these primes $(3/q)=-1$. In $\mathbf F_{q^2}$ put $\lambda=2+\sqrt3$. Its conjugate $2-\sqrt3$ is its inverse, so $\lambda^q=\lambda^{-1}$ and $n_q=\operatorname{ord}(\lambda)$ divides $q+1$. The order $m_q=\operatorname{ord}_q(29^4)$ divides $q-1$. [Note 77](77-the-order-at-the-full-cofactor.md) already supplies $\ell_-^a\mid m_q$ with the stated bounds.

For the second order, start with $E=\operatorname{lcm}(1,\ldots,100{,}000)$. In $E$ raise the exponent of each prime $l\le1{,}000$ to $\lfloor\log_l(R_b+1)\rfloor$, obtaining $T_b$. The following three exact computations take place in the quotient ring $(\mathbf Z/R_b)[X]/(X^2-4X+1)$.

| $b$ | Bits in $T_b$ | $\gcd(R_b,\operatorname{Tr}(X^{T_b})-2)$ |
|---:|---:|---:|
| 227 | 506,412 | 1 |
| 483 | 926,680 | 1 |
| 739 | 1,347,721 | 1 |

If $X^{T_b}=A X+B$, its trace is $4A+2B$. At $q\equiv5\bmod12$, reducing the quotient gives the degree-two field over $\mathbf F_q$. There $\operatorname{Tr}(\lambda^{T_b})-2=(\lambda^{T_b}-1)^2/\lambda^{T_b}$. The gcd therefore shows $n_q\nmid T_b$. Since $n_q\le q+1\le R_b+1$, some $\ell_+^c\mid n_q$ escapes both the bound for small prime bases and the bound for small prime powers. This gives both plus-side inequalities. Finally $\gcd(q-1,q+1)=2$ makes the two odd primes distinct. [Exact Pell-unit replay](../scripts/benchmark_pell_torus_orders.gp) · [Lean prime-power extraction](../lean/BenchmarkSquareHit.lean)

## Two independent restrictions on a return

At this same $q$, let $u,v$ be integers with $29^u\lambda^v=\pm1$ in $\mathbf F_{q^2}$. Raising to $q+1$ gives $29^{2u}=1$, and raising to $q-1$ gives $\lambda^{-2v}=1$. Hence $\ell_-^a\mid u$ and $\ell_+^c\mid v$. In particular the order of the single element $29\lambda$ is divisible by their product and exceeds **110,000,000,000**. This is a lower bound for a period in the degree-two residue field. It supplies no upper bound for a return coming from the fixed trace at its square prime.

An actual prime removed from $R_{483}$ gives a control. At $q=6{,}358{,}997$, the orders of $29,\lambda,29\lambda$ are $227{,}107$, $3{,}179{,}499$ and $722{,}086{,}479{,}393$. Here $q+1=2\cdot3\cdot1{,}059{,}833$. As a control for a nontrivial gcd, $\operatorname{Tr}(\lambda^3)=52$ gives $\gcd(65,52-2)=5$.

The two residual primes in the eight 483 near models also satisfy $r\equiv5\bmod12$ and $\gcd(r,\operatorname{Tr}(\lambda^{T_{483}})-2)=1$. They pass this norm-one test, although their thirteenth- and seventy-ninth-power characters exclude them from the actual row. [Eight certified models](78-moving-power-tests-at-483.md#replacement-controls-with-nontrivial-cubic-and-seventh-symbols)

Actual divisors on two further benchmark rows illustrate the size of the prime power versus the size of its base. Both primes divide their indicated $K_b$ exactly once, and both satisfy the two order conditions.

| $b$ | $q$ | $\operatorname{ord}_q(29^4)$ | $\operatorname{ord}(\lambda)$ | Factorization on the relevant side |
|---:|---:|---:|---:|:---|
| 42,366,179 | 6,157,013 | 1,539,253 | 3,078,507 | $q+1=6\cdot1013^2$ |
| 23,635,266,531 | 414,285,317 | 103,571,329 | 207,142,659 | $q-1=4\cdot10177^2$ |

Thus the large divisor can be the square of a smaller prime on either side under the same numerical order restrictions. The controls use modular exponentiation at $q^2$ to check the valuation at the original trace.

Independent trial division of the 2,161-digit $R_{739}$ through $10^{10}$ found no factor. Thus every prime in that residual, including the odd-valuation prime above and any ramified-prime witness in Note 79, is greater than $10^{10}$. Set the environment variable `ABC_739_EXTENDED_TRIAL=1` for the extended division in the verifier. [PARI/GP replay](../scripts/benchmark_pell_torus_orders.gp) · [Application to the signed trace](79-root-characters-on-the-signed-739-word.md)

## The prime supplied by a Gaussian coordinate

There is a small witness on any square removal from \(U=13^i29^j\), with \(i,j\ge0\). In a Gaussian factorization write \(U+i=(A+iB)(X-iY)^2\), \(g=X^2+Y^2>1\) and \(m=A^2+B^2\), so \(U^2+1=mg^2\). The imaginary part makes \(B\) odd. The existing fundamental-unit theorem already gives \(|B|>1\). Indeed, if \(|B|=1\), put \(a=|A|\) and \(m=a^2+1=Df^2\) with \(D\) squarefree. The case \(a=0\) would put a square at \(U^2+1\). For \(a>0\), the algebraic integer \(a+f\sqrt D\) has norm \(-1\) and lies strictly between 1 and \(U+gf\sqrt D\). But the latter is the least unit greater than one at this embedding by Note 12. This argument allows even exponents and composite \(g\). [Fundamental-unit theorem](12-supported-pell-units.md)

Consequently \(B\) has an odd prime divisor \(r\). The equation \(B(X^2-Y^2)-2AXY=1\) gives \(\gcd(A,B)=1\), so \(m\equiv A^2\not\equiv0\pmod r\). In particular **every such \(r\) is distinct from every prime of \(m\)**. On a qualifying square hit \(m=2s\) and \(A\ne0\), hence \(r^2\le B^2<2s\). The large-period prime \(q\) above divides \(s\). A bound at the small coordinate prime \(r\) would need a further argument to constrain a return at \(q\). The same coprimality shows that the specific parameter \(4A/B\) is nonintegral. Existence of a different integral parameter for an isomorphic quartic field is a separate question. [Lean residue-field implication](../lean/BenchmarkSquareHit.lean)
