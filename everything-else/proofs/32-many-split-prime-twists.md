# Several split primes preserving two benchmark twists

Fix the odd negative and even positive benchmark seeds with disjoint odd supports from Note 29. Choose $k\ge1$ distinct primes $q_1,\ldots,q_k$ in its simultaneous preserving coset, and put $u=\prod_iq_i$. For **three** such primes, the limiting proportion of products that preserve ordinary 2-Selmer dimension one on both twists is **one half**, even after fixing all three vectors of symbols at primes dividing $d$. For every fixed $k$ there is an exact fraction. It stays above $0.4194$ after averaging over those vectors. The fractions are relative to primes in the specified coset; they apply when all $q_i$ range in the same interval $(X,2X]$. [Seeds, coset and the two-prime case](29-split-prime-twists.md)

Let $R$ be the symmetric Rédei matrix over $\mathbf F_2$, $r=\dim\ker R$, $W=\operatorname{im}R$, and $n=\dim W$. On $W$ use the nondegenerate symmetric pairing $B(a,b)=v^{\mathsf T}Rw$ for $Rv=a$ and $Rw=b$. For a prime $q_i$ in the coset let $a_i=([q_i/p])_{p\mid d}\in W$. Write $e_{ij}=[q_i/q_j]=[q_j/q_i]$ for the additive mutual Legendre symbol. All these primes are $1\bmod4$. Define $h_0=1$ and
$$
h_s=\prod_{j=1}^{\lceil s/2\rceil}(1-2^{1-2j})\quad(s\ge1).
$$
The limiting fraction of ordered tuples giving simultaneous preservation is
$$
F_k(n)=
\begin{cases}
h_{k-1}, & k\text{ odd},\\
h_{k-2}\bigl(1-(1-2^{-n})2^{1-k}\bigr), & k\text{ even}.
\end{cases} \tag{1}
$$
The same fraction holds for the squarefree products, since each has precisely $k!$ orderings. At $k=2$ this gives $(1+2^{-n})/2$. For both parities $F_k(n)\ge h_k>\prod_{j\ge1}(1-2^{1-2j})=0.419422\ldots$.

## The exact first-descent criterion

Define a symmetric $k\times k$ matrix $A$ by $A_{ii}=1$ and $A_{ij}=B(a_i,a_j)$ for $i\ne j$. If $b_i$ are the standard coordinate vectors, form
$$
T=A+\sum_{i<j} e_{ij}(b_i+b_j)(b_i+b_j)^{\mathsf T}. \tag{2}
$$
**Both twisted seeds retain ordinary 2-Selmer dimension one exactly when $T$ is invertible.**

Indeed let $C$ be the old split-prime column matrix of either seed, $J$ its old bottom block, and $g_i=\binom{a_i}{h_i}$ the new column before adding the other new coordinates. Each $h_i$ records the characters of $q_i$ at that seed's old split primes. The shifted old block $M$ has bottom block $J+\operatorname{diag}(\sum_i h_i)$ and remains invertible. If $M\binom{v_i}{y_i}=g_i$, the top rows force $y_i=0$ since $a_i\in W$ and $C^{\mathsf T}$ maps $\ker R$ bijectively to the old border space. Thus $Rv_i=a_i$, $C^{\mathsf T}v_i=h_i$, and eliminating $M$ contributes $B(a_i,a_j)$ at every new pair of coordinates, including the diagonal. The individual coset condition fixes each diagonal after its own correction to one. Each other new prime scales its residual roots by that prime, adding $e_{ij}$ at both diagonals and both off-diagonal entries. This gives (2) on each seed. The other isogeny descent matrix is its effective transpose before elimination, including the sign determined by the dyadic test. These are precisely the odd, dyadic and real local conditions established in Note 29. [Effective transpose and the old-diagonal shift](29-split-prime-twists.md#the-descent-matrices-after-adjoining-a-prime)

Consequently the two full isogeny Selmers for either seed both have dimension $j=1+\operatorname{nullity}(T)$, after restoring the rational class $[2d]$. The ordinary Selmer group maps to one of these with kernel of dimension $j-1$ and image containing the nonzero rational torsion image. For $j=1$ its dimension is one. For $j>1$ it is at least $j$. For successful products this proves rank zero, vanishing of the 2-primary Tate–Shafarevich group and, by the rank-zero 2-converse theorem, nonvanishing of the central value on each twist. [Isogeny exact sequence and rational torsion](19-benchmark-two-descent.md#the-equations-at-the-primes-of-d-and-m) · [Burungale–Tian, Theorem A](https://arxiv.org/pdf/2611.11566v2#page=2)

## Counting the matrices

For the moment fix $a_1,\ldots,a_k$ and let the mutual bits range independently. The edge matrices in (2) form a basis for the symmetric matrices killing $\mathbf1$. Their off-diagonal entries freely specify one bit per pair; vanishing row sums then specify every diagonal. Thus $T$ is uniform among symmetric forms with the fixed functional $T(\mathbf1,\cdot)=A(\mathbf1,\cdot)$. In a basis beginning with $\mathbf1$, its first row and column are fixed and the other symmetric block is uniform. The top-left entry is $\mathbf1^{\mathsf T}A\mathbf1=k\bmod2$.

For odd $k$, elimination at this unit diagonal leaves a uniform symmetric Schur complement of size $k-1$. For even $k$, if $A\mathbf1=0$ then every $T$ is singular. Otherwise take a second basis vector pairing to one with $\mathbf1$ and complete the basis using vectors annihilated by that first functional. The initial block has rows $(0,1)$ and $(1,c)$ and is invertible for either $c$. Eliminating it leaves a uniform symmetric block of size $k-2$. Therefore, conditional on the vertex vectors, the success fraction is $h_{k-1}$ for odd $k$, and for even $k$ it is $h_{k-2}$ when $A\mathbf1\ne0$ and zero otherwise. For $k\ge3$ each of these fractions is less than one, so vertex characters alone can never guarantee preservation for every mutual sign pattern.

Here $h_s$ is the probability that a uniformly random symmetric $s\times s$ matrix is invertible. The first diagonal is one with probability $1/2$, leaving a uniform block of size $s-1$. If it is zero, the rest of the first row is nonzero with probability $1-2^{1-s}$ and the same two-dimensional elimination applies. Thus $h_1=1/2$ and $2h_s=h_{s-1}+(1-2^{1-s})h_{s-2}$ for $s\ge2$. Induction gives $h_{2j}=h_{2j-1}$ and $h_{2j-1}=(1-2^{1-2j})h_{2j-2}$, proving the displayed product.

To average the even case, the $a_i$ range independently and uniformly over $W$. Nondegeneracy gives a unique $t\in W$ with $B(a,t)=B(a,a)$ for all $a$, since the right side is linear in characteristic two. Put $s=\sum_i a_i$. Then $A\mathbf1=0$ precisely if $B(a_i,s+t)=1$ for every $i$. For $s=t$ this is impossible. Conditional on $s\ne t$, the first $k-1$ vectors remain independent uniform, giving probability $2^{1-k}$ for their equations. The last equation follows because $k$ is even and $B(s,s+t)=0$. Since $s$ is uniform on $W$, this gives $\Pr(A\mathbf1=0)=(1-2^{-n})2^{1-k}$ and proves (1).

## Prime ranges and the quadratic large sieve

Write $M=16\cdot377d\,|m_-|t_+$ for the common modulus, where the even seed has discriminant $8t_+$. Write $J$ for the index of the simultaneous preserving coset used here. Note 29 gives $J=O(2^r)$ and shows that each $a\in W$ occurs equally often in it. More precisely, prescribing $a$ cuts the coset to a coset of index $J2^n$. For fixed data the prime number theorem in arithmetic progressions therefore gives the vertex distribution. For successively chosen primes the Chinese remainder theorem also shows that each mutual sign pattern has the same iterated density. [Coset and vertex distribution](29-split-prime-twists.md#two-split-primes-in-the-same-coset)

For a common dyadic interval fix all vertex vectors, hence the allowed prime classes for each coordinate. Expand an edge-pattern indicator as a sum of products of mutual quadratic symbols. In a nonconstant product choose one edge $(i,j)$ and fix the other $k-2$ distinct primes. The remaining sum has shape
$$
\sum_{X<p,q\le2X}\alpha_p\beta_q(q/p),\qquad |\alpha_p|,|\beta_q|\le1.
$$
The weights incorporate all residue restrictions, exclusions of the fixed primes and all symbols incident to those primes. The Jacobi symbol vanishes on the remaining diagonal $p=q$. Heath-Brown's quadratic large sieve over odd squarefree integers, applied after Cauchy–Schwarz in $p$, bounds this sum by $O_\epsilon(X^{3/2+\epsilon})$ uniformly in the weights. Indeed the outer squared weights sum to $O(X)$ and the large-sieve second moment is $O_\epsilon(X^{2+\epsilon})$. Summing over the other primes gives $O_\epsilon(X^{k-1/2+\epsilon})$ for each nonconstant product. For fixed $k$, any union of edge patterns has the corresponding uniform-pattern fraction of the constant term up to $O_{k,\epsilon}(X^{k-1/2+\epsilon})$. The constant term counts the tuples with the prescribed vertex restrictions; omitting repetitions costs $O_k(X^{k-1})$. This proves (1) in simultaneous boxes, without assuming independence between varying Legendre symbols. [Heath-Brown, Theorem 1, p. 237](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf#page=3)

There is a uniform moving-$d$ form. Fix $k,\kappa>0$ with $k$ integral, let $X\ge d^\kappa$, and take the small benchmark seeds, so $\log M\ll\log(2d)$. Put $P_X=\operatorname{Li}(2X)-\operatorname{Li}(X)$. In each vertex coset the Dirichlet GRH prime-count estimate gives $P_X/(J2^n)+O(\sqrt X\log^2(2MX))$ uniformly. Character orthogonality averages the individual GRH errors with total absolute coefficient one. Now $r+n=\omega(d)\ll\log(2d)/\log\log(3d)$, hence $J2^n=d^{o(1)}$. Every vertex coset therefore has a relative prime-count error tending uniformly to zero. The sum of the large-sieve errors over the $2^{kn}$ vertex tuples is $O_{k,\epsilon}(2^{kn}X^{k-1/2+\epsilon})=o((P_X/J)^k)$. Consequently the number of successful squarefree products of $k$ primes from the coset in $(X,2X]$ is
$$
\bigl(F_k(n)+o(1)\bigr)\frac{(P_X/J)^k}{k!}.
$$
For any fixed $k$ and $\eta>0$, taking $X=d^{\eta/k}$ puts these multipliers in $(d^\eta,2^k d^\eta]$. This is a fixed-$k$ asymptotic as $d$ varies. [Dirichlet GRH verification](https://math.mit.edu/~drew/shortgrh/) · [Uniform prime estimates used for benchmark multipliers](27-inert-twist-multipliers.md)

The same counting formula holds for growing $k$ in a shorter box under Dirichlet GRH. At step $i$, fix any history of distinct $q_1,\ldots,q_{i-1}$ in $(X,2X]$ and prescribe $a_i\in W$ and each of the $i-1$ bits $[q_i/q_j]$. The vertex condition specifies a coset of index $J2^n$ modulo $M$. The earlier primes are distinct and prime to $M$, so the Chinese remainder theorem supplies independent quadratic tests at these primes. Together they specify one nonempty coset of index $J2^{n+i-1}$ modulo $M\prod_{j<i}q_j$, whose units already exclude repetitions. Uniformly in the prescribed data, the number of choices for $q_i$ is
$$
 \frac{P_X}{J2^{n+i-1}}
 +O\!\left(\sqrt X\,\log^2\!\big(2M(2X)^k\big)\right).
$$
Indeed, the normalized character expansion of any coset indicator has coefficient absolute sum one. The Dirichlet GRH estimate applies even to imprimitive characters, with the displayed modulus in the error. [Uniform rational character estimate](27-inert-twist-multipliers.md#the-bound-as-the-kernel-varies)

Put $H=\binom{k}{2}$ and $\epsilon_X=CJ2^{n+k}\log(2X)\log^2(2M(2X)^k)/\sqrt X$ for a sufficiently large absolute $C$ and $X\ge3$. The relative error at every step is at most $\epsilon_X$ since $P_X\asymp X/\log(2X)$. If $k\epsilon_X=o(1)$, induction for any prescribed ordered sequence of vertex and edge labels bounds its tuple count between $(1-\epsilon_X)^k$ and $(1+\epsilon_X)^k$ times
$$
 \prod_{i=1}^{k}\frac{P_X}{J2^{n+i-1}}
 =\frac{(P_X/J)^k}{2^{nk+H}} .
$$
There are $2^{nk+H}$ label patterns, and the exact matrix calculation gives $F_k(n)$ as the fraction that pass. The multiplicative errors are uniform in the patterns, so their sum gives relative error $O(k\epsilon_X)$ also for the successful tuples. Each successful product is counted exactly $k!$ times. Thus the product count is $(1+O(k\epsilon_X))F_k(n)(P_X/J)^k/k!$.

In particular, for fixed $\eta>0$, set $X=d^{\eta/k}$ and use the small seeds. If $k=o(\log\log d)$ then $\log(J2^{n+k})=O(\omega(d)+k+1)=o(\log X)$ and $\log(2M(2X)^k)=O_\eta(\log(2d))$. Consequently $k\epsilon_X=X^{-1/2+o(1)}$. This gives the asymptotic for squarefree products with exactly $k$ distinct prime factors as $k$ grows. Their sizes lie in $(d^\eta,2^k d^\eta]$, with upper endpoint $d^{\eta+k\log(2)/\log d}=d^{\eta+o(1)}$. The factorial bound $d\ge(\omega(d)+1)!$ gives $\omega(d)\le(1+o(1))\log d/\log\log d$. Thus even $k\sim c\log\log d$ is allowed for fixed $0<c<\eta/(2\log 2)$, since $\log(k\epsilon_X)\le(\log 2-\eta/(2c)+o(1))\log d/\log\log d$.

A separate construction allows $k$ to grow. At step $i$ impose $B(a_i,a_j)=0$ and $(q_i/q_j)=1$ for all $j<i$, in addition to the coset conditions. These are at most $2(i-1)$ extra quadratic character tests. All rational tests admit the identity, and the required quartic sign is still free over their multiquadratic field. Adjoining the preceding primes to the modulus excludes repetitions. The least-prime-in-a-coset estimate gives
$$
q_i\ll4^{r+2(i-1)}\log^2\!\left(2M\prod_{j<i}q_j\right).
$$
This forces $T=I_k$. With $L=\log(2M)$, if $k(r+k+\log L)=o(L)$, induction gives $\log u=O(k(r+k+\log L))$: while the accumulated log product is at most $L$, the next log prime is $O(r+i+\log L)$, and their sum is $o(L)$. For the small seeds, even at maximal $r$, one may thus take $k\to\infty$ with $k=o(\log\log d)$ and produce a simultaneous preserving multiplier $u=d^{o(1)}$. This is existence for a specified set of mutual signs. The counts concern nonvanishing and leave the sizes of the individual central values and odd Tate–Shafarevich groups open. [Lamzouri–Li–Soundararajan, Theorem 1.4](https://arxiv.org/pdf/1309.3595#page=3)

## Exact checks

The finite check enumerates every symmetric binary matrix through size five. For both the alternating and the nonalternating nondegenerate forms on a two-dimensional $W$, it also enumerates every vertex tuple and every edge pattern through $k=4$, checking the conditional law and (1) separately.

At $b=1$ use seeds $-47$ and $+824$. For $(373,2609,3389)$ the residual matrix has rank three, and ordinary 2-cover descent gives dimensions $(1,1)$ on each displayed curve and its dual. For $(373,1637,2053)$ the residual matrix is the all-ones matrix of rank one. On each displayed curve the ordinary dimension is three and on its dual it is five. Thus the nullity-two case can distinguish the ordinary groups on the two isogenous curves. [Exact finite enumeration and direct PARI descents](../scripts/split_prime_laplacian.py)
