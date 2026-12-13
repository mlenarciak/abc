# The order at the full cofactor

Write $b=227+256j$ with $j\ge0$, $U=13\cdot29^b$, $K=(U^2+1)/2=sp^2$ and $p^4\ge29^{3b}$, with $p$ prime. Since $K<29^{9b/4}\le p^3$, we have $s<p$ and $p\nmid s$. Also $5\mid K$ and $p>5$, so $5\mid s$. At **each** of $M=s,ps,K$, the exact group order is

$$
  |\langle 13,29\rangle\bmod M|=16\operatorname{ord}_M(29^4).
$$

The factor 16 matters when applying a count of distinct group elements to infer the order of the single element $29^4$. At $p$, or at $p^2$, the corresponding factor is 4. [Prime-modulus argument and size bounds](71-exponent-lattices-at-a-square-hit.md)

## Why the cofactor forces two incompatible signs

Every prime divisor of the odd number $K$ is $1\bmod4$, since $U^2\equiv-1$ there. The Jacobi symbol gives

$$
 (29/s)=(29/K)=(K/29)=(2/29)=-1.
$$

Here $29\equiv1\pmod4$ and $2K\equiv1\pmod{29}$. Hence some prime $q$ of odd valuation in $s$ satisfies $(29/q)=-1$. The order of 29 modulo $q$ contains the entire 2-part of $q-1$, so is divisible by four. A power of 29 equal to $-1\bmod q$ would need an even exponent. At 5 the same exponent must be odd, since $29\equiv-1\pmod5$. Thus $-1$ is absent from $\langle29\rangle\bmod M$. Since $U$ has order four and $U^2=-1\bmod M$, the two subgroups $\langle U\rangle$ and $\langle29\rangle$ intersect trivially. They generate $\langle13,29\rangle$. Finally $4\mid\operatorname{ord}_M(29)$, which proves the formula. At 483 neither 5 nor 6,358,997 supplies the nonresidue. Their respective orders are 2 and 227,107, so the odd-valuation witness lies in the actual 1,407-digit cofactor and exceeds $10^{10}$. [Trial division](70-the-exact-squarefree-kernel-at-483.md) · [Lean parity lemma](../lean/BenchmarkSquareHit.lean)

At 739 the difference is visible at $M=305$. The residue of $U$ is 172. The order of 29 is 12, and $\langle U\rangle$ intersects $\langle29\rangle$ only at 1. This gives a group of order 48 and $\operatorname{ord}_{305}(29^4)=3$. The short fraction $29/169$ is $11\bmod305$ and its fourth power is 1, although its square is $121\bmod305$.

For comparison the hexagon of [Note 71](71-exponent-lattices-at-a-square-hit.md#counting-products-of-both-fixed-bases) gives $|\langle13,29\rangle\bmod M|\ge 3(\log M)^2/(2\log13\log29)$ on these same-row moduli. Indeed the lattice with image $\{\pm1\}$ has index $|\langle13,29\rangle|/2$ and the open hexagon of area $3(\log M)^2$ has no nonzero lattice point. The resulting order floor is $3(\log M)^2/(32\log13\log29)$. Substituting the factor 4 from a cyclic prime-power unit group here would overstate the floor fourfold. The stronger prime-power packing at $p^2$ still applies on the branch $29^{p-1}\equiv1\pmod{p^2}$.

The uniform two-row gcd estimate gives a separate asymptotic result even at a composite modulus. Put $L=\operatorname{ord}_M(29^4)$. Then $M$ divides both $F_b=1+169\cdot29^{2b}$ and $F_{b+2L}$, since $29^{4L}=1\bmod M$. As $M\to\infty$, one has $L\to\infty$, and the estimate $\sup_b\log\gcd(F_b,F_{b+h})=o(\sqrt h)$ gives $L/(\log M)^2\to\infty$. This recovers any fixed constant asymptotically. The argument supplies no numerical threshold for the three particular rows. On the regular branch it also implies $\log V/(pb)\to\infty$ for the independent positive returns defined below, by taking $M=p$. [Two-row proof](50-squareclasses-and-common-divisors.md#the-common-divisor-of-two-rows) · [Earlier order specialization](52-quadratic-sparse-positions.md) · [Corvaja–Zannier, Proposition 2](https://arxiv.org/pdf/math/0311030#page=7)

## A finite bound in both branches, without factoring the cofactor

At each of $b=227,483,739$, every qualifying $p$ has

$$
 m_p=\operatorname{ord}_p(29^4)>1{,}100{,}000,
 \qquad \text{some prime }\ell>10{,}000\text{ divides }m_p.
$$

Let $E=\operatorname{lcm}(1,\ldots,1{,}100{,}000)$. In $E$ raise the exponent of each prime $q\le10{,}000$ from $\lfloor\log_q1{,}100{,}000\rfloor$ to $\lfloor\log_q K\rfloor$, obtaining $T$. Every integer at most 1,100,000 divides $T$, as does every integer at most $K$ whose prime factors are all at most 10,000. For the three rows, the respective exact values of $\gcd(K,29^{4T}-1)$ are **2,434,270,510,565**, **158,974,925**, and **305**. Each is strictly below $29^{3b/4}\le p$. Either excluded order condition would put $p$ into this gcd. This proves both inequalities. The same test applies to **each** prime dividing $K$ outside the support of the displayed gcd. In particular at 483 it applies to the actual odd-valuation nonresidue $q$ identified above, even if a qualifying $p$ does not exist. The large prime factors of the two orders may differ. [Exact PARI/GP replay](../scripts/benchmark_composite_orders.gp)

In particular **every prime factor** of the 1,407-digit $Q=(169\cdot29^{966}+1)/(50\cdot6{,}358{,}997)$ at 483, and **every prime factor** of $(169\cdot29^{1478}+1)/610$ at 739, satisfies both order bounds. The quotients are each coprime to the corresponding $G$. No size or square-divisibility assumption is needed for either statement. Every such prime $q$ is therefore $1\bmod\ell$ for at least one prime $\ell>10{,}000$.

On the regular branch the order of $29^4$ at $p^2$ equals $p m_p$. Every $V=13^u29^v$, $u,v\ge0$, with $v\ne bu$ and $V^4\equiv1\pmod{p^2}$ has $p m_p\mid v-bu$. The finite bound gives $\log V>1{,}100{,}000\,p\log(13)/b$ on these three rows. Producing a smaller return on a qualifying row remains open.

## Exact common divisors across 1,100,000 benchmark rows

Write $K_b=(1+169\cdot29^{2b})/2$, and denote the corresponding computed gcd above by $G_b$. For every prime $q\mid K_b/G_b$ there is a **single prime power** $\ell^a\mid\operatorname{ord}_q(29^4)$ with both $\ell>10{,}000$ and $\ell^a>1{,}100{,}000$. Indeed the order does not divide $T$, so one of its prime powers exceeds its counterpart in $T$. Since the order is less than $K_b$, all its powers at primes up to 10,000 are covered. At every remaining prime $\ell$, the definition of the least common multiple covers every $\ell$-power at most 1,100,000. In particular either $\ell>1{,}100{,}000$ or $\ell^2\mid q-1$ with $\ell>10{,}000$. At $q$ we have $13^4=(29^4)^{-b}$. Since $\ell>b$ on the three certified rows, the $\ell$-adic valuations of the orders of $13,29,13^4,29^4$ coincide.

If $q$ also divides $K_{b+256k}$, division of the two trace-square congruences gives $29^{512k}=1\bmod q$. Thus $\ell^a\mid128k$ and $\ell^a\mid k$. In particular **no prime of the residual $K_b/G_b$ occurs in the next 1,100,000 benchmark rows**. This also applies backwards whenever $b+256k$ is a benchmark exponent. The earlier certificate at 483 covered displacements through 400,000. [Earlier separation at 483](64-the-second-period-nine-trace.md#what-is-known-about-the-unrestricted-integer-at-483)

More generally the exclusion holds at every nonzero displacement $k$ whose prime factors above 10,000 are all at most 1,100,000 and occur only to the first power. This includes arbitrarily large displacements supported on primes at most 10,000. The transfer from a missed order to one prime power and the cancellation of a coprime stride are both formalized. [Lean transfer lemmas](../lean/BenchmarkSquareHit.lean)

For these displacements the **exact** common divisor can be read off from the known factors alone. Here $[n\mid k]$ is 1 if $n$ divides $k$, and 0 otherwise.

| Starting exponent $b$ | $\gcd(K_b,K_{b+256k})$ |
|---:|:---|
| 227 | $5\cdot613^{[153\mid k]}\cdot794215501^{[15273375\mid k]}$ |
| 483 | $5^{1+[5\mid k]}\cdot6358997^{[227107\mid k]}$ |
| 739 | $5\cdot61^{[3\mid k]}$ |

For each known prime power $d\mid G_b$, its occurrence in the common divisor is equivalent to $\operatorname{ord}_d(29^{512})\mid k$. At $d=5,25,61,613,6{,}358{,}997,794{,}215{,}501$ these orders are respectively $1,5,3,153,227{,}107,15{,}273{,}375$. These formulas determine when primes from each of three fixed rows can recur. A size-qualified square prime must already divide the row at its first appearance in the progression. The gap calculation covers ordinary prime divisors as well. A different prime could still give a size-qualified square at a new row. [Order and common-divisor controls](../scripts/benchmark_paired_returns.py) · [First-occurrence theorem](18-first-square-hit.md)

The large prime $\ell$ also genuinely has to move in one sense. Put $R_b=K_b/G_b$. For each of the three pairs of starting rows, direct Euclidean division gives $\gcd(R_b-1,R_c-1)=4$. Fix any odd prime $\ell_0$. On at least two of the three rows there is an actual prime $q\mid R_b$ with $\ell_0\nmid q-1$. Otherwise every prime of two residuals would be $1\bmod\ell_0$, forcing both residuals to be $1\bmod\ell_0$. In particular a single odd prime cannot witness the order certificate simultaneously for every prime factor of two different rows.
