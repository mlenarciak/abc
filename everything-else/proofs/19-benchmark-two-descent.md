# A class-group bound for 2-descent on the benchmark

Let $x=29^b$, $b>0$, and write $1+(13x)^2=2dY^2$ with $d>0$ odd and squarefree. These hypotheses include the benchmark progression. Every odd prime of $d$ is $1\bmod 4$ and prime to $13\cdot29$. For any signed squarefree integer $m\ne0$, let $E_m$ be the twist of the benchmark curve $B^{(d)}$ by $m$, and put $K=\mathbf Q(\sqrt{2d})$. Define

$$
S=\{q:q\text{ prime},\ q\mid m,\ q\nmid 754d,\ (2d/q)=1\},\quad
s=\#S,\quad h=\#\{q\in S:q\equiv3\bmod4\},\quad t=\#\{q\in\{13,29\}:q\mid m\}.
$$

Write $r_4(K)=\dim_{\mathbf F_2}(2\operatorname{Cl}^+(K)/4\operatorname{Cl}^+(K))$. Then unconditionally

$$
\operatorname{rank}E_m(\mathbf Q)+\dim_{\mathbf F_2}\Sha(E_m)[2]
\ \le\ 2r_4(K)+2s-h+3+t. \tag{1}
$$

In particular one can add arbitrarily many inert twist primes without increasing the right side. The element $13x+Y\sqrt{2d}$ has norm $-1$, so the narrow and ordinary class groups agree in this family. [Benchmark curve and discriminant](09-quartic-twist-and-bennett-skinner-frey.md)

## Choosing auxiliary primes with prescribed quadratic symbols

Let $\chi_1,\ldots,\chi_k$ be quadratic Dirichlet characters whose conductors divide $M$. Write $s$ for the dimension of their span over $\mathbf F_2$, and assume a prescribed sign vector is compatible with their relations. That vector specifies a coset of the common kernel in $(\mathbf Z/M\mathbf Z)^\times$ of index $2^s$. The already verified Dirichlet GRH and Lamzouri–Li–Soundararajan's Theorem 1.4 give a prime $q$ in that coset with $q\ll 4^s(\log(2M))^2$. If the number of independent signs is fixed this is a squared-logarithm bound. When the task is to enlarge the span of the sign vectors already obtained, the inverse image of that span is a proper subgroup. Theorem 1.1 gives a prime outside it with $q\ll(\log(2M))^2$, uniformly in $s$. Repetition supplies a basis of the character-image space using at most $s$ such primes. These are auxiliary-prime selection statements. The local Selmer bound (1) holds unconditionally from its descent argument. [Lamzouri–Li–Soundararajan, Theorems 1.1 and 1.4](https://arxiv.org/pdf/1309.3595#page=2) · [Independent check of Dirichlet GRH](https://math.mit.edu/~drew/shortgrh/)

Uniformly prescribing *every* pattern at a prime $q\le C(\log M)^2$ is impossible for a fixed absolute $C$. Take $M$ to be the product of the first $s$ odd primes and use the individual Legendre symbols. The Chinese remainder theorem realizes $2^s$ distinct patterns, whereas $\log M=O(s\log(2s))$ and each prime realizes at most one. For $s=16$, $M=961380175077106319535$ and there are only 357 primes up to $49^2$, already an upper bound for $(\log M)^2$. When the independent characters come from the prime divisors of $M$ and a bounded number of fixed characters, $4^s=M^{o(1)}$. Thus the index loss still fits a subpower budget. It matters whenever the argument requires a polylogarithmic bound for one specified pattern.

## Local conditions on both isogenous curves

Put $A=4Yd^2m$, $B=2d^3(13x)^2m^2$. The curves associated to the point $(0,0)$ are

$$
 E_m:y^2=X(X^2+AX+B),\qquad E'_m:y^2=X(X^2-2AX+B'),\qquad
 B'=A^2-4B=8d^3m^2 .
$$

Both $B,B'$ have squareclass $2d$. The quadratic discriminants of the two models are $B'$ and $16B$, so both curves have exactly one rational point of order two. On either model the Kummer map for the incoming 2-isogeny assigns $X$ to a point with $X\ne0$, the constant coefficient to $(0,0)$ and 1 to the point at infinity. A global Selmer class has a signed squarefree representative supported on primes dividing the corresponding constant coefficient. This support statement follows from the quartic equations for 2-isogeny descent. [Aguirre–Lozano-Robledo–Peral, §2, equations (3)–(5) and Lemma 2.1](https://alozano.clas.uconn.edu/wp-content/uploads/sites/490/2014/01/ALP-2-23-07.pdf#page=3)

* If $p\mid d$ and $u=v_p(m)$, the constant on each model has valuation $3+2u$, while the coefficient of $X$ in the quadratic has valuation at least $2+u$. For $v_p(X)\le1+u$, the term $X^2$ has strictly lowest valuation in the quadratic. For $v_p(X)\ge2+u$ the constant has strictly lowest valuation. Since $1+p\mathbf Z_p$ consists of squares, the two cases force the class of $X$ to be 1 and $2d$, respectively. The two distinguished points attain both classes. This covers $p\mid m$ and $p\mid Y$.
* At $q\mid m$, $q\nmid754d$, the coefficient of $X$ in the quadratic is divisible by $q$ and its constant has valuation two. If $(2d/q)=-1$, then at $v_q(X)=1$ the quadratic divided by $q^2$ has nonsquare discriminant modulo $q$ as a polynomial in $X/q$. Thus the cubic has valuation three there and has no square value. For all other valuations the strict-minimum test applies. The two local Kummer images consist precisely of the two unit squareclasses. Such an inert $q$ supplies no prime in either global representative.
* If $q\in S$, let $z_1,z_2$ be the distinct nonzero roots modulo $q$ of $Z^2+A_0Z+B_0$, where $A_0=A/q$ and $B_0=B/q^2$. Their product is a square, so $z_2=z_1v^2$ for some $v$. At $v_q(X)=1$, solvability requires $X/q$ to reduce to a root. At all other valuations the strict-minimum test gives a square class equal to 1. Lifting a root gives a local point of order two, so the exact image is $\{1,[qz_1]\}$, using any unit lift of $z_1$. The dual roots are $A_0\pm2\sqrt{B_0}=-z_1(1\pm v)^2$, up to ordering. Hence the unit squareclass of the dual generator differs by the factor $-1$.
* At the real place $B,B'>0$, while $A$ and $-2A$ have opposite signs. On the model for which the coefficient of $X$ in the quadratic is negative, the cubic is strictly negative for $X<0$. Its Selmer representatives must be positive.

## The equations at the primes of $d$ and $m$

List $p_1,\ldots,p_n\mid d$, and write $[a/p]=(1-(a/p))/2\in\mathbf F_2$ for the additive Legendre symbol of a unit at $p$. If a squarefree Selmer representative $c$ has $v_{p_i}(c)=e_i$, the first local condition is

$$
\left[(c/p_i^{e_i})/p_i\right]
+ e_i\left[((2d)/p_i)/p_i\right]=0 .
$$

On the $n$ coordinates corresponding to $p_j\mid d$ the coefficient matrix is

$$
R_{ij}=[p_j/p_i]\quad(i\ne j),\qquad R_{ii}=[((2d)/p_i)/p_i].
$$

The discriminant of $K$ is $8d$, with prime discriminants $8,p_1,\ldots,p_n$. The full Rédei matrix is symmetric by quadratic reciprocity and $(8/p_i)=(p_i/2)$. Its columns and rows sum to zero. Deleting its row and column at 2 gives exactly $R$ and preserves its rank, since each deleted row or column is the sum of those retained. Rédei's formula now gives $n-\operatorname{rank}R=r_4(K)$. [Stevenhagen, Theorem 3.1 and equation (16), pp. 631–633](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/128E98F4B96AB15B77CDF63E6E27D447/S0305004121000335a.pdf#page=5)

At $q\in S$ the corresponding equation is $[(c/q^e)/q]+e[z_1/q]=0$, with $e=v_q(c)$. Form the two square coefficient matrices using just the rows and columns at primes of $d$ and $S$. They share the leading block $R$. Every other entry agrees except for the $q$-diagonal at $q\equiv3\bmod4$, by the dual-root identity. Their combined rank is at least $2\operatorname{rank}R+h$. Indeed, take an invertible submatrix of $R$ of size $\operatorname{rank}R$ and eliminate its rows and columns on both matrices. The elimination uses the same coefficients on the two sides. The residual matrices still differ by the same rank-$h$ diagonal, so the sum of their ranks is at least $h$. Adding further columns for fixed primes or signs preserves this lower bound. On the model subject to the real sign condition, fix the sign to be positive before forming the matrix.

The finite support sizes on the $B$ and $B'$ models are at most $n+s+3$ and $n+s+1+t$, respectively. The first includes $2,13,29$. On the second only 2 is automatic, because $B'=8d^3m^2$. Together the groups have at most one free sign. Subtracting the matrix ranks, the sum of the two isogeny Selmer dimensions is at most $2r_4(K)+2s-h+5+t$. In the isogeny-to-2-Selmer exact sequence the initial kernel has dimension one, since the unique rational point of order two on $E_m$ maps to zero. The ordinary 2-Selmer sequence contributes one more rational torsion dimension besides the Mordell–Weil rank. Subtracting these two dimensions proves (1). [Klagsbrun–Lemke Oliver, Theorem 3](https://link.springer.com/article/10.1186/s40687-014-0015-4) · [Stoll, the Selmer exact sequence](https://arxiv.org/abs/math/0611694)

## Two small negative twists with trivial 2-primary Sha

Take the positive choice of $Y$. Put $r=r_4(K)$ and $k=\max(1,r)$. There are two coprime **negative odd fundamental discriminants** $m_1,m_2$, each prime to $754d$, with

$$
 |m_i|\le\bigl(C\log^2(2d)\bigr)^k,\qquad
 E_{m_i}(\mathbf Q)\text{ of rank zero},\qquad
 \Sha(E_{m_i})[2^\infty]=0 ,
$$

where $C$ is absolute. Each twist has exactly $k$ prime factors. In particular $|m_i|\le d^{2+o(1)}$ as $d\to\infty$, and the bound is polylogarithmic in $d$ at bounded $r$. The construction uses Dirichlet GRH through the verified prime-selection theorem above. Burungale–Tian's rank-zero 2-converse then gives $L(E_{m_i},1)\ne0$, and Gross–Zagier–Kolyvagin gives finiteness of the full Tate–Shafarevich group. Its order is therefore odd. The converse used here is Theorem A of the December 5, 2026 preprint. The deduction gives qualitative nonvanishing. A uniform lower bound for these central values and a uniform upper bound for the odd orders remain open. [Burungale–Tian, Theorem A and its introduction](https://arxiv.org/pdf/2611.11566v2#page=2)

**Choosing the primes.** If $r>0$, construct $r$ distinct split primes $q_j$ such that the column matrix $C_{ij}=[p_i/q_j]$ has $C^{\mathsf T}:\ker R\to\mathbf F_2^r$ bijective. At each step choose a nonzero $u$ in the part of $\ker R$ annihilated by all preceding columns and set $P_u=\prod p_i^{u_i}$. Require $(2d/q_j)=+1$ and $(P_u/q_j)=-1$. This strictly increases the evaluation rank. Take $q_j\equiv1\pmod4$ until the last step. On the last prime also require that $m=-\prod q_j\equiv1\pmod4$ and that $(Ym/13)=(Ym/29)=-1$. These conditions use at most five independent quadratic characters, represented by $2d,P_u,-1,13,29$. Independence follows from the valuation at 2, the nonempty support of $P_u$ in $d$, the disjoint primes 13 and 29, and the sign. Thus the coset index is at most 32 at every step. For $r=0$ take a single inert $q$ with the same three final sign conditions, omitting $P_u$. In particular $m$ is squarefree and $m\equiv1\pmod4$ in both cases.

The characters have modulus dividing $8\cdot13\cdot29d$. With this modulus the witness $u$ also precludes repetition within the list. To obtain the second list enlarge the modulus by $|m_1|$, excluding its primes. Since $r\le\omega(d)\le(1+o(1))\log d/\log\log d$ by the factorial bound, $\log(2d|m_1|)\ll\log(2d)$. The same absolute-constant bound $q_j\ll\log^2(2d)$ works in both lists. The factorial bound also gives the stated exponent two on $|m_i|$.

**The two local matrices.** Choose an odd squarefree representative by multiplying its class, when necessary, by the rational torsion class $[2d]$. That class occurs on both curves. At $p=13,29$ one has $v_p(B)=2a>0$, $A$ a unit and $(A/p)=-1$. For $v_p(X)<0$ the term $X^3$ forces even valuation. For $0<v_p(X)<2a$ the leading term $AX^2$ has nonsquare unit. At $v_p(X)=2a$ the valuation is already even. For $v_p(X)>2a$ the leading term $BX$ again requires even valuation. Thus neither prime occurs in a representative on the $B$ side. The dual constant $B'$ is a unit at both primes. At an inert twist prime the earlier local test excludes it. All remaining odd variables are among the $p_i$ and split $q_j$.

For either curve the corresponding coefficient block is

$$
\begin{pmatrix} R&C \\ C^{\mathsf T}&J\end{pmatrix}.
$$

Quadratic reciprocity gives the transpose since $p_i\equiv1\pmod4$ for every $i$. For a positive representative these rows are homogeneous. Pairing $Rx+Cy=0$ with $\ker R$ forces $y=0$. Then $x\in\ker R$ and the remaining rows give $C^{\mathsf T}x=0$, so $x=0$. This proof works for every lower-right block $J$. At $r=0$ the block is just the invertible $R$. [Lean matrix theorem over any field](../lean/SelmerDepth.lean)

On $E_m$ one has $A<0$ and $B>0$, so there is no real point with $X<0$. Hence the odd normalized representative is positive and the block gives 1. On the dual side, first allow either sign. Every $p_i\equiv1\pmod4$, so the $p_i$ rows retain the homogeneous equation $Rx+Cy=0$. This already forces $y=0$. The remaining odd representative is $c=\pm\prod p_i^{x_i}$ with $|c|\equiv1\pmod4$.

The dual coefficients $A'=-2A$ and $B'=8d^3m^2$ both have valuation three at 2. If $v_2(X)\le0$, the equation divided by $X^3$ has right-hand factor $1+A'/X+B'/X^2\equiv1\pmod8$, so $X$ is a square in $\mathbf Q_2$. If $v_2(X)=1$ the cubic has valuation three. For $v_2(X)\ge2$ its valuation is $v_2(X)+3$, which can be even only for odd $v_2(X)$. The torsion class $[B']$ also has odd valuation. Thus every local image of even valuation is a square. The odd normalized $c$ is $1\pmod8$, forcing the positive sign, and the full homogeneous block gives $c=1$.

Both isogeny Selmer groups now consist exactly of $1,[2d]$. The isogeny exact sequence above yields $\dim\operatorname{Sel}_2(E_m)\le1$, with equality from rational two-torsion. Consequently the rank is zero and $\Sha(E_m)[2]=0$, which rules out elements of every positive 2-power order. The ordinary Selmer corank at 2 is zero as required for the analytic corollary.

PARI's ordinary 2-cover descent confirms dimension one for all six negative twists below. For comparison it gives dimension two for all six positive twists with the same absolute parameters. At $b=17$ it independently checks both matrices of size nine for each of the two unrelated choices. These $b$ are controls in the defining family. The construction also applies on the benchmark progression. [Prime search, two local blocks and direct 2-cover descent](../scripts/benchmark_redei.gp)

| $b$ | $r_4(K)$ | $m_1$ | $m_2$ |
|---:|---:|---:|---:|
| 1 | 1 | $-47$ | $-331$ |
| 2 | 0 | $-11$ | $-19$ |
| 17 | 2 | $-37\cdot23$ | $-61\cdot151$ |

## One Cassels–Tate pairing value for a positive twist

Take $m>0$ odd fundamental, prime to $754d$. Use the same independent split-prime columns (or one inert prime if $r=0$), and impose $(Ym/p_0)=+1$, $(Ym/p_1)=-1$ where $\{p_0,p_1\}=\{13,29\}$. Such local conditions can again be imposed during the last prime choice. Write $\phi:E_m\to E'_m$ for the isogeny with kernel generated by $(0,0)$. Then $\operatorname{Sel}^{\phi}(E_m)$, whose classes are tested on $E'_m$, has dimension one. On $E_m$ the corresponding group $\operatorname{Sel}^{\hat\phi}(E'_m)$ has dimension three. After quotienting the latter by the rational torsion image $[2d]$, its Cassels–Tate pairing is an alternating form on a two-dimensional space. If the pairing of a basis is nonzero, $\dim\operatorname{Sel}_2(E_m)=1$. If it is zero, $\dim\operatorname{Sel}_2(E_m)=3$. The nonzero case gives analytic rank zero and trivial $\Sha(E_m)[2^\infty]$ as above. The dimension-three case alone does not determine the rank. [Fisher, Theorem 2.1(i) and Lemma 2.2](https://arxiv.org/pdf/1509.03234#page=4) · [Lean proof of the two-dimensional radical dichotomy](../lean/SelmerDepth.lean)

To prove the dimensions, first remove $[2d]$ on each side so every representative is odd. On $E'_m$ the real place forces positivity since $-2A<0$, and the invertible block forces the representative to be 1. On $E_m$ both real signs occur because $X^2+AX+B$ has two distinct negative roots. At $p_0$ both classes of odd valuation occur. For $X=p_0u$ with any unit $u$, the quantity $X+A+B/X$ has square unit residue $A$. Their products give the full local squareclass group. At $p_1$ the valuation argument above excludes all odd valuations. The simple root $-A$ of the quadratic modulo $p_1$ lifts to a local point of order two. Its abscissa is a nonsquare unit since $p_1\equiv1\pmod4$ and $(A/p_1)=-1$. Thus both unit classes occur.

On $E_m$ an odd class passes the dyadic test precisely when it is $1$ or $-1\pmod8$. For negative even $v_2(X)$, $1+A/X+B/X^2\equiv1\pmod8$ gives the square class. At $v_2(X)=0$, $X^2+AX+B\equiv7\pmod8$, so only the class $-1$ occurs, and $X=-1$ realizes it. For positive even $v_2(X)$ the cubic has odd valuation since $v_2(B)=1$. Thus the odd representative $c$ has the sole condition $(2/c)=1$, with the even character of conductor eight interpreted also on negative integers.

In fact this condition follows by adding the $p_i$ rows. One has $R\mathbf1=([2/p_i])_i$, $C^{\mathsf T}\mathbf1=([2/q_j])_j$ since the $q_j$ split, and $\sum_i[p_0/p_i]=[2/p_0]$ since $(2d/p_0)=+1$ by the benchmark equation. The sign of $c$ has zero coefficient in this sum. The two free choices are therefore the sign and $v_{p_0}(c)\bmod2$. Given them, the invertible block has exactly one solution in the remaining variables. The local images at $p_i$ and split or inert twist primes were computed above. At every other odd prime of good reduction the image is exactly the two unit classes, by reduction of the 2-isogeny over the residue field and invertibility on the formal group. This proves that the normalized group has exactly four elements.

Fisher's pairing on $\operatorname{Sel}^{\hat\phi}(E'_m)$ has radical the image of $\operatorname{Sel}_2(E_m)$. In the isogeny exact sequence the incoming map from $E'_m[\hat\phi](\mathbf Q)$ accounts for all of the one-dimensional $\operatorname{Sel}^{\phi}(E_m)$, so $\operatorname{Sel}_2(E_m)$ injects into this radical and fills it. The rational class $[2d]$ is always in the radical. An alternating form on the remaining two-dimensional quotient has rank zero or two according to its single basis-pair value. This proves the claimed dichotomy.

Both possibilities occur with the **same first-descent matrices**. At $b=1$ take $m=401$ and $m=1009$. Both are prime, congruent to $1\pmod{16}$, split in $\mathbf Q(\sqrt{2d})$, and give $(m/13)=-1$, $(m/29)=+1$. For $d=5\cdot61\cdot233$ they give the same column $(0,1,1)^{\mathsf T}$ and the same diagonal bit on both models. PARI gives ordinary 2-Selmer dimensions $1$ and $3$, respectively, on $E_m$, and dimension $3$ on both isogenous curves. It certifies Mordell–Weil rank zero for both $E_m$. Thus $\Sha(E_{401})[2]=0$, while $\Sha(E_{1009})[2]$ has dimension two. In this control $+401$ and $-47$ give witnesses of opposite signs, both with trivial 2-primary groups. Every quadratic Dirichlet character unramified outside $2\cdot13\cdot29d$ is a product of the characters at 2 and the listed odd Legendre symbols. These characters and the two split-line diagonals therefore allow both pairing values. In fact, for $M=16\cdot377d=428664080$, the prime $401+17M^4$ has the same residue as 401 modulo $M^4$, the same two diagonal bits, and ordinary dimensions $(3,3)$ with Mordell–Weil rank zero. Even specifying the full residue $401\bmod M^4$ leaves both pairing values possible. The next note computes the missing value from a Gaussian quadratic symbol and constructs a positive twist with a uniform polynomial size bound. [Exact local symbols and ordinary 2-covers](../scripts/benchmark_redei.gp) · [Opposite-sign witnesses](26-opposite-sign-benchmark-twists.md)

## What finite depth controls

Put $H=2r_4(K)+2s-h+3+t$. For every $k\ge1$,

$$
\#\Sha(E_m)[2^k]\le 2^{kH}.
$$

Indeed multiplication by 2 from the subgroup killed by $2^{i+1}$ into the subgroup killed by $2^i$ has kernel contained in $\Sha[2]$. Induction uses only the finiteness of the subgroup killed by 2. It also proves finiteness at each subsequent depth. A Lean version proves the cardinal inequality for every finite abelian ambient group, by the first isomorphism theorem. [Lean proof](../lean/SelmerDepth.lean)

As $d\to\infty$, if $|m|\le d^C$ for a fixed $C$, then $H=O_C(\log d/\log\log d)$, since $r_4(K)\le\omega(d)$ and $s\le\omega(|m|)$. This elementary prime-count bound follows by comparing an integer of $\omega$ distinct prime factors with $\omega!$. Thus even for $k=o(\log\log d)$ the subgroup killed by $2^k$ has size $d^{o(1)}$. The ordinary support bound for 2-isogeny descent also suffices for this asymptotic conclusion. Formula (1) gives a sharper bound on each individual twist. Large orders in the 2-primary group and the odd-primary parts remain possible.

There is a separate existence result for each fixed base curve $E=B^{(d)}$. The two 2-division fields of the isogenous pair both equal $K=\mathbf Q(\sqrt{2d})$. By Klagsbrun’s Lemma 4.1 the curve acquires a cyclic 4-isogeny over $K$ and has no such isogeny over $\mathbf Q$. The ground field $\mathbf Q$ has a real embedding and zero complex places, so its twists have varying 2-Selmer parity. Klagsbrun’s Theorem 1.3 then gives $\gg_E X/\log X$ quadratic twists with absolute fundamental discriminant below $X$ and $\dim\operatorname{Sel}_2=1$. On each of them the rank is zero and $\Sha[2^\infty]=0$, since $\Sha[2]=0$. The counting constant and the onset of the bound may depend on $E$. Locating such a twist with a specified central-value lower bound uniformly as $d$ varies is a further problem. [Klagsbrun, Theorem 1.3, the parity criterion in §1, and Lemma 4.1](https://arxiv.org/pdf/1201.5408)

## An explicit subset of the benchmark progression

For $F_j=1+169\cdot29^{454+512j}=2d_jY_j^2$, at least a fraction $4/61$ of all indices satisfy $r_4(\mathbf Q(\sqrt{2d_j}))\le\omega(d_j)-2$. One can certify this without factoring $F_j$. At $p=5$ or $61$, if $F_j\bmod p^2$ is $p$ times a nonsquare unit, then $v_p(F_j)=1$. Thus $p\mid d_j$, $p\nmid Y_j$, and $F_j/p$ has the same local unit squareclass as $2d_j/p$. The corresponding diagonal of $R$ is 1. The off-diagonals between these two primes vanish since $(61/5)=(5/61)=1$. Simultaneous hits therefore give a two-by-two identity submatrix.

The multiplicative orders of $29^{512}$ modulo $5^2$ and $61^2$ are 5 and 183. Starting from $169\cdot29^{454}$ and multiplying by $29^{512}$ at each step modulo the respective prime square gives 2 and 30 hits in the two periods. As the periods are coprime, exactly $60$ classes modulo $915$ pass this sufficient test. Other local conditions can force the same rank bound at additional indices. [Lean periodicity and count](../lean/BenchmarkRedeiPeriod.lean) · [Independent PARI check](../scripts/benchmark_redei.gp)

## Numerical checks

The small control exponents $b=1,3,5,7,9,11$ have $r_4(K)=1,1,0,0,0,1$, respectively. On the first two, PARI independently certifies that the class groups are $C_{12}\times C_2\times C_2$ and $C_{1144}$. At $b=1$, direct 2-cover descent on 24 signed twists satisfies (1). For $m=-21$ the observed rank plus $\dim\Sha[2]$ is 4 and the bound is 6. The controls include both signs, shared primes, and 42 split-prime checks of the dual-root identity. The local script separately checks 395,136 rational $X$ values against the valuation conditions. [Rédei and 2-cover checks](../scripts/benchmark_redei.gp) · [Local squareclasses](../scripts/benchmark_selmer_local.gp)
