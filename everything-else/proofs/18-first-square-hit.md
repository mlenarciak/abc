# The first square hit of an exceptional prime

On the benchmark put $x_j=29^{227+256j}$ and $F_j=1+169x_j^2$. An index is exceptional if a prime $p$ satisfies $p^2\mid F_j$ and $p^4\ge x_j^3$. Such a $p$ is odd, prime to $13\cdot29$, and $1\pmod4$, since $-1$ is a square modulo $p$ and $F_j$ has valuation one at 2. Thus $p\ge5$.

**Every exceptional index is the very first index where its exceptional prime divides a term, and that first occurrence is already a square hit. Each exceptional index has exactly one such prime.** These facts give an exact prime-by-prime reformulation of benchmark finiteness. [Lean gap lemma](../lean/BenchmarkSquareHit.lean) · [Benchmark definition](09-quartic-twist-and-bennett-skinner-frey.md)

Suppose $i<j$ and $p^2$ divides both $F_i$ and $F_j$. Write $k=x_j/x_i=29^{256(j-i)}>1$. Subtraction gives
$$
k^2 F_i-F_j=(k-1)(k+1).
$$
The factors differ by two, hence $p^2$ divides one factor and $k\ge p^2-1$. Since $p\ge5$, one has $4<k$ and $p^2\le2k$, so $p^4\le4k^2<k^3\le x_j^3$. This excludes a second exceptional hit for the same prime. Conversely, two distinct exceptional primes at a single index would have the product of their squares at least $x_j^3$, while this product must divide $1+169x_j^2<x_j^3$ throughout the progression.

## First occurrence modulo the prime

If $p$ merely divides $F_i$ and $F_j$ at $i<j$, the same subtraction gives $p\mid k-1$ or $p\mid k+1$. Thus $k\ge p-1$. Since $169x_i^2\ge p-1$, this gives
$$
x_j\ge (p-1)^{3/2}/13.
$$
For $p\ge 52^6$ this exceeds $p^{4/3}$, since $p-1\ge p/2$ and $52>13\cdot2^{3/2}$. Every exceptional prime is above this cutoff already at the first progression index, since $p\ge29^{681/4}>52^6$. Consequently an exceptional square hit is the prime's first occurrence even modulo $p$.

Write $j_0$ for the least nonnegative discrete logarithm of $-C^{-2}$ to base $a=29^{512}$ modulo $p$, when it exists, where $C=13\cdot29^{227}$. Set $b_0=227+256j_0$ and $q_p(t)=(t^{p-1}-1)/p\pmod p$. The two remaining tests are exactly
$$
q_p(13)+b_0q_p(29)=0\pmod p,\qquad 29^{3b_0}\le p^4.
$$
Indeed $u=-13^2 29^{2b_0}$ is 1 modulo $p$. Raising $u$ to the exponent $p-1$ preserves the valuation of $u-1$. Modulo $p^2$, binomial expansion gives $u^{p-1}=1+2p(q_p(13)+b_0q_p(29))$. This proves the equivalence with a square hit at $j_0$. If both Fermat quotients are zero, every ordinary hit of this prime lifts. For $q_p(29)\ne0$ the condition prescribes $b_0\equiv-q_p(13)/q_p(29)\pmod p$. [Note 00](00-effective-abc.md) bounds the index of every size-qualified hit. Since $p^2$ divides the corresponding positive integer, it also bounds the prime. [Prime-field and prime-square controls](../scripts/benchmark_orders.py)

## An equivalent window modulo the prime square

Let $C=13\cdot29^{227}$ and $a=29^{512}$. For each eligible prime $p$, set $m_p=\operatorname{ord}_{p^2}(a)$. If $-C^{-2}$ lies in $\langle a\rangle$ modulo $p^2$, let $J_p\in[0,m_p)$ be its discrete logarithm to base $a$. Otherwise $p$ has no square hit. All its square hits are $J_p+k m_p$ for nonnegative integers $k$. This statement also covers primes for which $29^{p-1}\equiv1\pmod{p^2}$.

The exceptional indices are therefore in bijection with primes having a defined $J_p$ in the following window:
$$
\frac{\log(\sqrt{p^2-1}/13)}{\log29}
\ \le\ 227+256J_p\ \le\ \frac{4\log p}{3\log29}.
$$
The lower inequality follows from divisibility. The upper one is the exceptional size condition. For example $p=5$ first hits at $j=1$ with period 5, and $p=61$ first hits at $j=176$ with period 183. Neither first hit is exceptional. [Direct enumeration modulo prime squares](../scripts/benchmark_orders.py)

For ordinary primes in the sense $v_p(29^{p-1}-1)=1$, write $m=\operatorname{ord}_p(a)$. Then $m_p=pm$ by lifting, and $29^{256m}\equiv\pm1\pmod p$ gives $29^{256m}\ge p-1$. Consequently there are $O(m_p/p)$ eligible indices even if one keeps the whole interval from zero to the upper cutoff. This argument by itself does not locate the first hit inside its period. [Prime-power lifting argument](16-benchmark-prime-orders.md)

## The next digit of a square hit

Use the integer Fermat quotients $Q_t=(t^{p-1}-1)/p$. At a square hit $U=13\cdot29^b$, put $m=(U^2+1)/p^2$ and $L=(Q_{13}+bQ_{29})/p$. The square-hit criterion above makes $L$ integral. A second-order binomial expansion gives
$$
 m\equiv 2L-b(b+1)Q_{29}^2\pmod p .
$$
Indeed, raise $1-mp^2=-U^2$ to $p-1$ and compare the coefficients through $p^2$ with $(1+pQ_{13})^2(1+pQ_{29})^{2b}$. At the square hits $(p,j)=(5,1),(61,176),(233,4314),(509,26261)$, the resulting digits are $2,20,106,392$, respectively. These rows lie below the exceptional size threshold. [Lean congruence](../lean/PrimeSquareRelations.lean) · [Integer replay](../scripts/gaussian_prime_square.py)
