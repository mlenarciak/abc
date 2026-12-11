# The lattice remaining after a Gaussian return

Put $U=13\cdot29^b$, $K=(U^2+1)/2=sp^2$, $R=(U+1)/(U-1)$. Assume that $p$ is a size-qualified prime on the benchmark, so $p\nmid s$. Let $\Lambda_m$ be the lattice of pairs $w=r+it$ with $(U^rR^t)^4=1\bmod p^{8m-2}$. For $m=2,3,4$ the Gaussian image of this lattice, after division by an explicit Gaussian integer, has index **exactly $C_m s^{4m-6}$**, where $C_m=2,152,232921$, respectively. The power of $p$ cancels. This gives arithmetic restrictions coming from the actual cofactor, and a ceiling on what its shortest vector can establish by an operator-norm bound.

## Three integer operators

Let $\eta=U+(K-1)i$, $x=\bar\eta$, $y=\eta$, and $d=2m-3$. The two lists in the table are coefficients of $P(T)$ and $Q(T)$ in increasing order. Define

$$
 \Phi=\sum_j P_j x^{d-2j}y^{2j},\qquad
 \Psi=\sum_j Q_j x^{d-1-2j}y^{2j+1},\qquad
 Z(w)=(\Phi w-\Psi\bar w)/D.
$$

| $m$ | $P_j$ | $Q_j$ | $D$ | $A_m$ | $C_m$ |
|---:|---|---|---:|---:|---:|
| 2 | 3 | 1 | 2 | 2 | 2 |
| 3 | 105, 3 | 35, 9 | 8 | 19 | 152 |
| 4 | 65835, 2142, 1015 | 21945, 5730, 3045 | 128 | 779 | $299\cdot779$ |

These are the first three operators in the Schur–Wall construction reported by Neon. Here the local divisibility and norm estimates are needed only at these three specified levels. The columns $Z(1),Z(i)$ are integral. For an explicit check valid for every odd $U$, substitute $U=2k+1$, $K-1=4h$ into each column. Every coefficient in each real and imaginary component of the numerator is divisible by $D$. Equivalently, one can enumerate the residues $U$ modulo $2D$, since $(U^2-1)/2\bmod D$ is determined there. This is a finite polynomial identity. Since $|x|=|y|=K$, $|Z(w)|\le A_m K^d |w|$ by the triangle inequality. The table gives $A_m=(P(1)+Q(1))/D$. For $B^*(T)=T^{m-2}B(1/T)$, direct coefficient multiplication gives $P P^*-Q Q^*=C_m D^2 T^{m-2}$. It follows that the real determinant of $Z$ is $C_m K^{2d}>0$. [Matrix and coefficient replay](../scripts/benchmark_normalized_returns.py)

## Oriented divisibility and exact index

Choose the Gaussian prime $\pi$ above $p$ oriented by $i\mapsto\iota$, where $\iota^2=-1$ in $\mathbf Z_p$ and $U=\iota\bmod p^2$. Put $\tau=(U-\iota)/(U+\iota)$, $T=\tau^4$, and $S_j(T)=\sum_{k\ge0}T^k/(4k+j)$. Thus $v_p(\tau)=2$ and $v_p(T)=8$. Write $w_+=r+\iota t$, $w_-=r-\iota t$. The return condition is

$$
 w_+\equiv-\tau^2 \frac{S_3(T)}{S_1(T)} w_-\pmod {p^{8m-4}}.
$$

Indeed the logarithms of $U^4,R^4$ have valuation two. Their ratio is $\iota\arctan(\tau)/\operatorname{atanh}(\tau)$, by substituting $z=2\operatorname{atanh}\tau$ in $z^{-1}\int_0^z dv/\cosh v$. Comparing odd Taylor coefficients gives $(1-f)/(1+f)=\tau^2 S_3/S_1$ for $f=\arctan(\tau)/\operatorname{atanh}(\tau)$. This proves the congruence without dividing by $w_-$. In the original coordinates the coefficient of $r$ in the resulting return congruence $r+\iota f t=0$ is one, so $[\mathbf Z[i]:\Lambda_m]=p^{8m-4}$. [Logarithmic slope and its domain](71-exponent-lattices-at-a-square-hit.md#the-local-return-modulo-the-fourteenth-power)

At $+\iota$ one has $y/x=-\tau^2$, with $x$ a unit. At $-\iota$ the roles of $x,y$ reverse. The displayed coefficient lists give, by rational arithmetic,

$$
 P S_3-Q S_1=O(T^{m-1}),\qquad P^*S_1-Q^*S_3=O(T^{m-2}).
$$

These orders are also valid as valuation bounds after substituting $T$ at the qualifying prime. The coefficient of $T^k$ has valuation at least $-\lfloor\log_p(4k+3)\rfloor$. For $k\le4$ all denominators are units since $p>43$, and for $k\ge5$ one has $4k+3<43^{k-3}$. Thus the remaining tail has valuation at least 24. Also $S_1(T)$ is a unit. Substitution of the return congruence in $Z(w)$ now shows $v_\pi(Z(w))\ge4+8(m-1)$ and $v_{\bar\pi}(Z(w))\ge4+8(m-2)$. In each embedding the extra four comes from $\tau^2$. The divisor $D$ is a unit at $p$.

Consequently $\alpha=p^{8m-12}\pi^8$ divides $Z(w)$ and $|\alpha|^2=p^{16m-16}$. The normalized image $J=Z(\Lambda_m)/\alpha$ is an integral lattice, with index

$$
 [\mathbf Z[i]:J]=\frac{C_m(sp^2)^{4m-6}\,p^{8m-4}}{p^{16m-16}}=C_m s^{4m-6}.
$$

In fact $Z(w)\in(\alpha)$ suffices for $w\in\Lambda_m$ on a qualifying row. The index of $\Lambda_m$ in the preimage divides both $p^{8m-4}$ and $[\mathbf Z[i]:J]$. These integers are coprime since $p$ exceeds all the prime divisors of $C_m$. [Lean index cancellation](../lean/BenchmarkSquareHit.lean)

## Gaussian content on every benchmark row

Let $H=\gcd_{\mathbf Z[i]}(Z(1),Z(i))$, taking the associate with positive real and nonnegative imaginary parts. **For every $b=227+256j$, the three values of $H$ are $1,1+2i,5$.** Any Gaussian prime dividing both columns lies over a rational divisor of $C_mK$. At an odd prime it divides both columns precisely when it divides $\Phi$ and $\Psi$, since $2D$ is a unit there.

If $q^e\Vert K$, then $q\equiv1\bmod4$. In the orientation $i\mapsto U\bmod q$, $x$ is a unit and $y$ has valuation $2e$, since $y=-((U-i)/(1+i))^2$. The conjugate orientation exchanges $x,y$. The only term in $\Phi,\Psi$ supported on the unit coordinate has coefficient $P_0$ in the positive orientation and $Q_{m-2}$ in the negative orientation. These pairs are $(3,1)$, $(3\cdot5\cdot7,3^2)$ and $(3^2\cdot5\cdot7\cdot11\cdot19,3\cdot5\cdot7\cdot29)$. Since $29\nmid K$, only 5 can occur. Each affected coefficient has valuation one and every term involving the vanishing coordinate has valuation at least two. Thus the positive orientation contributes $1+2i$ at level 3 because $U\equiv2\bmod5$. Both orientations contribute at level 4.

For $q\nmid K$ use $C_2=2$, $C_3=2^3\cdot19$ and $C_4=13\cdot19\cdot23\cdot41$. A common inert prime would divide the determinant to at least the second power. The primes 19 and 23 each occur to exponent one when present. At 2, $U\equiv1\bmod1024$ permits evaluating the columns modulo 2 at $U=1$. The level-2 column $Z(1)=1$ and the level-3 column $Z(i)=19i$ there have odd norm, and $C_4K^{10}$ is odd. At level 4 the two evaluations of $Z(1)$ modulo 13 are $10,3$ at $i=5,-5$, since $13\mid U$. Modulo 41 the trace cycles through $40,4,25,23,31$ because $29^{256}\equiv37\bmod41$ has order five. At $i=9$ and $i=-9$ the corresponding values of $Z(1)$ are $29,15,16,16,15$. They exclude both primes above 41. [Finite residue checks](../scripts/benchmark_normalized_returns.py)

The full return image has Gaussian gcd $H\alpha$ up to a unit. Indeed $p^{8m-4}\mathbf Z[i]\subseteq\Lambda_m\subseteq\mathbf Z[i]$, so restricting the domain preserves the content at every Gaussian prime away from $p$. At either prime above $p$, the index of $J$ is coprime to $p$, so $J$ has no further common factor there.

## Tests that eliminate the unknown Gaussian prime

Every return now yields $v=Z(w)/(H\alpha)\in\mathbf Z[i]$. Put $M'=Z/H$ as an integer matrix. The following three tests on $v$ do not require the value of $p$.

1. The imaginary part of the eighth power of every Gaussian unit modulo 16 vanishes. This follows by checking all pairs of coordinates of opposite parity modulo 16. Thus $v$ lies in the column image of $M'$ modulo 16, because $\alpha$ is a rational unit there.
2. At an odd prime $q$ selected in the replay with $e=v_q(\det M')>0$, one column $a$ of $M'$ has invertible norm modulo $q$. If $t=\min(v_q(v_1),v_q(v_2))<e$, then $v'=v/q^t$ reduced modulo $q$ lies on the line of $a$ up to multiplication by an inverse eighth power. Indeed $q^e\mid\det(a,M'(w))$ for every $w$, and $M'(w)=\alpha v$. Dividing the determinant by $q^t$ leaves the line condition modulo $q$. The group of invertible Gaussian residues modulo rational units has order $h=q-(-1/q)$ and is cyclic, from the split product or the multiplicative group of the quadratic finite field. Hence $N(v')$ is a unit and $(a\overline{v'})^{h/\gcd(h,8)}$ must be a scalar modulo $q$. This tests both split and inert primes.
3. Set $D_v=P_0Q_{m-2}N(H)N(v)$, and remove from $K$ all prime factors of $D_v$ to full multiplicity to obtain $K_0$. Then $(D_v/K_0)=+1$. For any $q\mid s$ coprime to $D_v$, the two embeddings at $i=\pm U$ evaluate the image of $w$ to $P_0(2U)^d w_+/D$ and $-Q_{m-2}(2U)^d w_+/D$. Their product has squareclass $-P_0Q_{m-2}$, so comparison with $N(\alpha)N(H)N(v)$ gives $(D_v/q)=1$. Here $-1$ is a square at $q$, and $N(\alpha)$ is a square unit. A remaining factor $p^2$ contributes $+1$ to the Jacobi symbol.

The following entries are the first squared norm $n_1=N(v)$ surviving the tests and the first squared norm $n_2$ surviving off that first line. They are **lower bounds** for successive return lengths after scaling. The verifier covers the closed disk through the second entry. In addition to $5,13,19,23,41$, it uses the known row primes $613,794215501$ at 227, $6358997$ at 483 and 61 at 739, retaining the primes dividing $\det M'$. Primality and row valuations are checked in the [fourteenth-power replay](../scripts/benchmark_cofactor_directions.py).

| $b$ | $p^{14}$ | $p^{22}$ | $p^{30}$ |
|---:|---:|---:|---:|
| 227 | 17, 617 | 2,581, 10,324 | 247,153, 295,298 |
| 483 | 8, 353 | 461, 1,621 | 31,513, 93,757 |
| 739 | 97, 292 | 101, 1,189 | 4,957, 46,738 |

If $\lambda_j$ is the $j$th successive Euclidean minimum of $\Lambda_m$, then $A_m^2s^{4m-6}\lambda_j^2\ge N(H)n_j p^{8m-4}$. For instance at 483 the $p^{30}$ bound is $779^2s^{10}\lambda_1^2\ge787825p^{28}$. On four separately specified square hits, including two modified prime-base examples, the verifier checks all three levels by direct modular exponentiation on a full return basis, exact Gaussian division and comparison of the resulting index. [Exact calculations](../scripts/benchmark_normalized_returns.py) · [Quartic refinements at the first level](81-quartic-characters-of-return-directions.md)

## What the index allows

Write $\gamma_2=2/\sqrt3$. For any planar lattice $L$, its shortest squared length satisfies $\lambda_1(L)^2\le\gamma_2\det L$. A Gauss-reduced basis has angle between $60$ and $120$ degrees, which gives this bound directly. [MIT 6.854, analysis of Gauss reduction](https://ocw.mit.edu/courses/6-854j-advanced-algorithms-fall-2008/0bdb770204c2dabe6e94ea981b8a5784_lattices.pdf#page=7)

Even an exact value of $\lambda_1(J)$ in the transfer $\lambda_1(\Lambda_m)\ge p^{4m-2}\lambda_1(J)/(A_ms^{2m-3})$ can yield a squared lower bound of at most

$$
  \gamma_2\,(C_m/A_m^2)\,p^{8m-4}.
$$

The three ratios $C_m/A_m^2$ are $1/2,8/19,299/779$. All lie strictly below one, whereas Gauss reduction on $\Lambda_m$ alone gives the squared upper bound $\gamma_2 p^{8m-4}$. Thus using the normalized minimum and the stated operator norm cannot contradict the unrestricted planar upper bound at any of these levels, even with full knowledge of $s$. An upper bound from the fixed trace or a direction-sensitive argument could supply information absent from that comparison. [Lean scalar comparison](../lean/BenchmarkSquareHit.lean)
