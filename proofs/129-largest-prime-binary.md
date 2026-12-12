# The contribution of large primes in binary recurrences

For a fixed nondegenerate integer binary recurrence $u_n=a\alpha^n+b\beta^n$, [Paper 33](../papers/largest-prime-binary.pdf) ([source](../papers/largest-prime-binary.tex)) gives a written proof for independent review of a lower bound for **every sufficiently large index**. Put
$$
     L_n=\frac{\log n}{\log\log n},\qquad Y_n=n^{3/5}\exp(L_n/220).
$$
Then, with $h$ the absolute logarithmic height,
$$
  \sum_{p>Y_n}v_p(u_n)\log p =
        n h(\alpha/\beta)+O(n\exp(-L_n/10000)).
$$
The recurrence has integer initial terms and integer recurrence coefficients. The characteristic polynomial has distinct roots, $ab\alpha\beta\ne0$, and $\alpha/\beta$ has infinite multiplicative order. The constants may depend on the sequence.

Thus the greatest prime factor exceeds $Y_n$ for every sufficiently large $n$. This includes $2^n-3$. Compare the exponent $1/2$ in [Stewart, equation (4)](https://arxiv.org/pdf/2206.01275#page=2). His stronger Theorems 1 and 2 concern the multiplicatively dependent case and almost all indices respectively.

## Ingredients

* Normalize by $b\beta^n$ to get $1-Z$ with $Z=(-a/b)(\alpha/\beta)^n$. Away from a fixed finite set the full logarithmic contribution equals $n h(\alpha/\beta)+O(\log n)$ by the product formula and [Pasten, Theorem 2.1](https://arxiv.org/pdf/2312.03566#page=3).
* To count primes with valuation at least $A$, apply [Paper 32](128-mean-power-products.md) with one column in rank at most two. In the quadratic case the generators have norm one. The relevant Frobenius powers give exponents $p-1$ and $p+1$ at split and inert primes respectively.
* Sum the count over $A$. In rank two [Stewart, Lemma 5](https://arxiv.org/pdf/2206.01275#page=5) gives the upper cutoff. The leading term is of order at most $Y M^{2/3}(\log M)^{1/3}$ when the primes are bounded by $Y$ and the depths by $M$. The exponent $3/5$ comes from $1/(1+2/3)$. In rank one a height calculation suffices.

Theorem 2 also gives $P^+(2^n-3^m)\gg(B\log B)^{3/5}$ with $B=\max(m,n)$ for positive $m,n$, and a version in any fixed number of independent rational generators.

## Removing a prime square

Take $x=29^n$ and $u_n=1+169x^2$. If a prime $q$ satisfies $q^2\mid u_n$ and $q^4\ge x^3$, then $q$ already exceeds $Y_n$ for large $n$. Apply Corollary 6 to the **remaining cofactor** $m=u_n/q^2$. Write $H=\log m$, $L=\log n$ and $\lambda(t)=(\log t)/\log\log t$. We have $H/L\to\infty$ by [Paper 21](117-kummer-roots-and-projective-congruences.md), since the squarefree part of $u_n$ divides $m$.

For any divisor $m$ with $H/L\to\infty$ put
$$
  W=\begin{cases}
     (H/L)^{1/2} & H\le L^3,\\
     H/L^2       & L^3<H\le L^4,\\
     (H^3/L^2)^{1/5} & H>L^4 .
    \end{cases}
$$
The portion of $\log m$ from primes up to $W\exp(\lambda(W)/132)$ is $O(H\exp(-\lambda(W)/5500))$. In particular if $H\ge n^\delta$ for a fixed $\delta>0$, almost all of $\log m$ comes from primes above $H^{3/5}\exp(\lambda(H)/220)$. The estimate allows the prime factors of $m$ to vary with $n$. It counts multiplicities and does not rule out the proposed $q$.

## Verification

[Lean](../lean/LargestPrimeBinary.lean) checks selected steps including the finite sum over thresholds, all three cofactor ranges, exponent margins and the transfer to the square factor. [Tests](../scripts/largest_prime_binary.py) include 12,800 quadratic identities, 780 parameter choices and 1,174 benchmark prime divisibilities, including 167 by a prime square. The global and asymptotic arguments remain written mathematics.
