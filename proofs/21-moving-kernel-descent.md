# Two obstructions on the primes of a quartic kernel

Suppose $r>s>0$ are coprime odd integers, $3\nmid rs$, and

$$
r^4+s^4=2d h^2,\qquad d\ \text{odd and squarefree}.
$$

Every prime $p\mid d$ is $1\bmod8$, since $r/s$ has order eight modulo $p$. Also $d\equiv1\bmod3$. Two systems of linear equations over $\mathbf F_2$ give further necessary conditions on $d$ alone, for every possible $h$. For example, the first excludes $d=17\cdot281$. The second excludes $41\cdot881$, which passes the first. [Exact calculations](../scripts/moving_primes.gp) · [Lean certificate for the local calculation at 17 and 281](../lean/MovingPrimeBounds.lean)

**Moving-prime consequence.** Fix $k\ge1$ distinct primes $p_i\equiv1\bmod8$ which are pairwise quadratic residues, and put $d_0=\prod_i p_i$. Among primes $q\nmid 6d_0$ satisfying the three preliminary conditions stated below, exactly $(5/8)^k$ pass both systems for $d=d_0q$. Every rejected prime gives an empty kernel at **all** heights. For $d_0=17\cdot89$ the passing density is $25/64$ within this family. The finite count through $q=50000$ is 124 passing out of 304 eligible primes. The theorem concerns solvability of the two systems. A rational point still has to exist for a passing kernel.

## The necessary systems

Use the additive Legendre symbol $[x]_p\in\mathbf F_2$, equal to zero for a nonzero square and one for a nonsquare. For $i^2=-1\bmod p$ write $\sigma_p=[1+i]_p$. Either choice gives the same bit, since $(1+i)(1-i)=2$ is a square. Let $p_1,\ldots,p_n$ be the primes of $d$. Form the symmetric matrix

$$
 A_{ij}=[p_j]_{p_i}\ (i\ne j),\qquad A_{ii}=\sum_{j\ne i}A_{ij}.
$$

For each $m=1,2$ work in the norm-Euclidean ring $\mathbf Z[\sqrt{-m}]$. Choose $p_i=a_i^2+mb_i^2$ with $a_i,b_i>0$ and $a_i$ odd, and write $\pi_i=a_i+b_i\sqrt{-m}$. These choices are made separately in the two rings. Define $j_i=-a_i/b_i\bmod p_i$. At distinct indices put

$$
C^{(m)}_{ij}=[a_j-b_jj_i]_{p_i},\qquad
B^{(m)}_i=\sigma_{p_i}+\sum_{j\ne i} C^{(m)}_{ij}.
$$

**Claim.** Each of the two equations $A e^{(m)}=B^{(m)}$ must be soluble. Its unknown records which of the two conjugate factors above each $p_i$ occurs.

For $m=1$ factor $\alpha_1=(r^2+i s^2)/(1+i)$. For $m=2$ factor $\alpha_2=rs+(r^2-s^2)\sqrt{-2}/2$. Both norms equal $d h^2$. In each ring $\alpha_m$ and its conjugate are coprime. Their odd common divisors would divide both $r$ and $s$, and their norms are odd. Unique factorization therefore gives $\alpha_m=u\prod_i\pi_i^{(e_i)}\gamma^2$, where $\pi_i^{(e_i)}$ is either $\pi_i$ or its conjugate. All units of these two rings reduce to squares at $p_i\equiv1\bmod8$. This factorization also holds when some $p_i$ divide $h$.

Reduce the conjugate identity at the branch dividing $\alpha_m$. For $m=1$ the left side reduces to $(1-i)s^2$, of bit $\sigma_p$. The factor over $p$ itself has residue $2a$, a square: $(2/p)=1$ and $(a/p)=(p/a)=1$ since $p=a^2+b^2$. Here and below the symbols with composite odd denominator are Jacobi symbols.

For $m=2$ the left side reduces to $2rs$, whose character is $(-1)^{(p-1)/8}$ because $r/s$ has order eight. The self-factor again reduces to $2a$. For both rings $(b/p)=1$, by removing its power of two and using $p\equiv a^2$ modulo the odd part. In the second ring $-a/b$ is a square root of $-2$, and a square root of $-1$ is a square modulo $p$. Thus $(2a/p)=(\sqrt2/p)$. The product of the left-side and self-factor signs is $(-1)^{(p-1)/8}(\sqrt2/p)=\left(\frac{1+i}{p}\right)$. This gives the same bit $\sigma_p$ as in the first system. [Evink, Top and Top, Proposition 2.1, equivalence of conditions (1) and (3)](https://www.math.rug.nl/~top/Quaestiones.pdf#page=4)

For $i\ne j$, conjugating either branch changes its cross-symbol by $[p_j]_{p_i}$, since $\pi_j\bar\pi_j=p_j$. Conjugating both leaves it unchanged. Summing the changes gives exactly $(Ae)_i$. Moreover each $C^{(m)}$ is symmetric off the diagonal. Indeed with $M=a_i b_j+a_j b_i$ its two entries are $[M]_{p_i}$ and $[M]_{p_j}$ because the two $b$'s are squares locally. Their equality follows by rational quadratic reciprocity from

$$p_i p_j=(a_i a_j-mb_i b_j)^2+mM^2,$$

with $M$ coprime to $p_i p_j$ and $(2/p_i)=(2/p_j)=1$. This proves the claim. Summing the rows gives the preliminary condition $\sum_{p\mid d}\sigma_p=0$. The left kernel supplies further tests. In fact $A$ is the usual Rédei matrix of the positive discriminant $d>1$, and its nullity is one plus the 4-rank of the narrow class group of $\mathbf Q(\sqrt d)$. [Wang, Theorem 2.6](https://arxiv.org/pdf/1508.06552#page=6)

In the small controls both examples have $A=0$. At $17\cdot281$, $B^{(1)}=(1,1)$. At $41\cdot881$, $B^{(1)}=(0,0)$ and $B^{(2)}=(1,1)$. Among the 169 products of two distinct primes at most 1000 that pass the preliminary tests, the first system rejects 36, the second rejects 35, and 16 are rejected by both. [Independent matrix replay](../scripts/moving_primes.gp)

## Density for a moving last prime

For any fixed $d_0=\prod_{i=1}^k p_i$ with $p_i\equiv1\bmod8$, call a prime $q\nmid 6d_0$ eligible when

$$q\equiv1\bmod8,\qquad d_0q\equiv1\bmod3,\qquad \sigma_q=\sum_i\sigma_{p_i}.$$

Write $A_0$ for the matrix of $d_0$. With $\nu$ denoting nullity over $\mathbf F_2$, the relative natural density among eligible primes for passing both systems is

$$
 2^{-k}\!\!\sum_{\ell\in\mathbf F_2^k}4^{-\nu(A_0+\operatorname{diag}\ell)}. \tag{1}
$$

To see this, set $K=\mathbf Q(\zeta_8)$, fix $\pi_i$ in the Gaussian ring and $\theta_i$ above the same prime in $\mathbf Z[\sqrt{-2}]$. Over $K$ take square roots of

$$
-3,\quad 1+i,\quad p_i,\quad\bar\pi_i,\quad\bar\theta_i\quad(1\le i\le k).
$$

The $3k+2$ squareclasses are independent. At the four primes over each $p_i$ the last three valuation vectors, up to reordering the primes, are $1111,1100,1010$. A prime over $3$ detects $-3$. Finally $1+i$ is a nonsquare in $K$, as seen at the split prime 17 using $i=4$ and $(5/17)=-1$. The compositum is Galois over $\mathbf Q$: conjugating a quadratic-ring generator exchanges it with its norm divided by that generator, and $(1-i)/(1+i)=-i$ is a square in $K$.

For primes splitting in $K$, Chebotarev counts conjugacy-invariant sets of sign vectors by their proportion in this elementary abelian group. Eligibility fixes just the first two signs and so has density $1/16$ among all primes. Conditional on them, write $\ell_i=[p_i]_q$ and denote by $c^{(1)}$, $c^{(2)}$ the vectors of the two conjugate-generator signs at a chosen place over $q$. All three $k$-vectors are uniform when counting group elements. Changing the place can translate either $c$ by $\ell$. The tests below are invariant under these translations, so the count descends to rational primes. [Chebotarev density theorem, §3.2](https://www.college-de-france.fr/media/jean-pierre-serre/UPL9140953003901187132_14___Lectures_on_N_X.pdf#page=26)

Set $T=A_0+\operatorname{diag}\ell$. The matrix for $d_0q$ has upper-left block $T$, last column $(\ell,\sum_i\ell_i)^t$, and zero row sums. For each of the two systems the first $k$ equations are equivalent to

$$
 B^{(m)}_0+c^{(m)}\in\operatorname{im}T ,
$$

because $T\mathbf1=\ell$ absorbs the final branch choice. The last equation follows by summing the others and using eligibility and symmetry. Conditional on $\ell$, each image test costs a fraction $2^{-\nu(T)}$ and the two generator vectors are independent. This proves (1).

For pairwise quadratic-residue primes $A_0=0$ and $\nu(T)$ counts the zero coordinates of $\ell$. Each coordinate contributes $(1+1/4)/2=5/8$. Such cores exist for every $k$, for example by successively choosing primes congruent to one modulo eight times the preceding product.

The value $(5/8)^k$ is also the minimum possible value of (1). In a symmetric matrix with independent uniform diagonal bits, border a principal block $M$ by a fixed column $v$ and a fresh diagonal bit. If $v\in\operatorname{im}M$, eliminating it leaves a uniform scalar and the conditional mean of $4^{-\nu}$ is $(5/8)4^{-\nu(M)}$. Otherwise both possible bordered matrices have nullity $\nu(M)-1$: an element of their kernel has final coordinate zero, and $v$ imposes a nonzero functional on $\ker M$. Induction from the empty block proves the lower bound. This quantifies precisely how much these tests can remove for any fixed core. Equation (1) gives no uniform error term as the core grows, and no bound on $J$ at a surviving pair. [Height count with unrestricted primes](20-counting-moving-primes.md)

## Letting all the kernel primes vary

Fix an integer $k\ge2$ and let $E_k(X)$ count the squarefree $d\le X$ with exactly $k$ prime factors, all $1\bmod8$, satisfying $d\equiv1\bmod3$ and $\sum_{p\mid d}\sigma_p=0$. Let $B_k(X)$ count those passing both equations. Put

$$
L_k(X)=\frac{X(\log\log X)^{k-1}}{(k-1)!\log X},\qquad
b_n=\underset{S=S^t\in M_n(\mathbf F_2)}{\operatorname{mean}}\,4^{-\nu(S)} .
$$

Then $E_k(X)\sim4^{-(k+1)} L_k(X)$ and $B_k(X)\sim4^{-(k+1)} b_{k-1} L_k(X)$. This uses a single bound $d\le X$ on the whole product. When $k=2$ the passing fraction tends to $5/8$, and when $k=3$ it tends to $77/128$. Each represented $d$ must pass. Here $k$ stays fixed while $X$ tends to infinity.

At $X=10^7$, enumeration gives 13,341 eligible semiprimes and 8,447 that pass. [Semiprime and symmetric-matrix checks](../scripts/moving_primes.gp)

Write $d=mq$ with $q$ its largest prime, set $n=k-1$ and $P=X^{1/\log\log X}$. For $m\le P$, the field governing the last prime has degree $2^{3n+4}$ and $\log|\operatorname{disc}L_m|\ll_k\log(2m)$. Indeed the successive quadratic extensions above have integral radicands with norms bounded by fixed powers of $6m$, and each relative discriminant divides the ideal generated by four times its radicand. The discriminant tower formula gives the bound. Uniformly in these cores, $\log(X/m)/\log(|\operatorname{disc}L_m|[L_m:\mathbf Q]^{[L_m:\mathbf Q]})\to\infty$. The effective Chebotarev theorem of Thorner and Zaman therefore counts each conjugacy class with relative error $o(1)$ after retaining its possible exceptional-zero term. [Thorner–Zaman, Theorem 1.1 and Corollary 1.2](https://arxiv.org/pdf/1803.02823#page=3)

Since $L_m$ is Galois, any such simple real zero comes from a rational quadratic subfield. Its primitive character has conductor dividing $24m$, by the ramified-prime support and the formula for a quadratic fundamental discriminant. Landau–Page leaves at most one primitive character of conductor at most $24P$ with a real zero $\beta>1-c/\log(24P)$. For large $X$ it cannot be one of the finitely many characters ramified only at 2 and 3. If there is such an exceptional character, omit cores divisible by one prime $p_*>3$ of its conductor. For all remaining cores the relative exceptional term is $o(1)$ uniformly, since $(X/m)^{\beta-1}\ll\exp(-c\log(X/m)/\log(24P))$. The discarded cores have harmonic mass $O_k((1+\log\log X)^{n-1})$, by removing $p_*$ and summing over the other primes. [Heilbronn, *On real zeros of Dedekind zeta-functions*, Theorem 1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/C5957B0EA95C11C03686CE62D407E1DC/S0008414X00050926a.pdf/on-real-zeros-of-dedekind-functions.pdf) · [Ford et al., Landau–Page lemma 7.1](https://www.ams.org/jams/2018-31-01/S0894-0347-2017-00876-2/S0894-0347-2017-00876-2.pdf)

For each retained core the count of eligible $q\le X/m$ is therefore $(1+o(1))X/(16m\log X)$, and the passing count has the extra factor (1). Discarding $q$ below the largest prime of $m$ costs $O(P^2)$ in aggregate. The tail $P<m\le X^{n/(n+1)}$ costs $o(L_k(X))$ by the Chebyshev bound on $q$ and the elementary fixed-$n$ harmonic sum for squarefree products of $n$ primes, asymptotic to $(\log\log Y)^n/n!$ up to $Y$. Here $\log\log P\sim\log\log X$, and $X^{n/(n+1)}$ is the upper bound on $m$ from taking $q$ largest.

For the cores with all primes $1\bmod8$, the harmonic sum up to $P$ has the additional factor $4^{-n}$. The mutual quadratic characters are asymptotically uniform on the symmetric off-diagonal entries by Rhoades's fixed-$n$ theorem and partial summation; $n=1$ only needs the prime number theorem in progressions. Adding the independent vector $\ell$ in (1) makes the diagonal independently uniform as well. Thus the average of (1) tends to $b_n$. Summation gives both asymptotics. [Rhoades, Theorems 3.1 and 4.1](https://arxiv.org/pdf/0706.4344#page=11)

## A restriction on relative slopes at auxiliary primes

Fix a represented reference pair $(r_0,s_0)$ with the same $d$. Suppose a second represented pair satisfies

$$
 r\equiv r_0,\ s\equiv s_0\pmod8,\qquad d\mid rs_0-r_0s .
$$

**Relative square criterion.** For $\zeta=\zeta_8$ the quotient $(r-\zeta s)/(r_0-\zeta s_0)$ is a square in $K=\mathbf Q(\zeta)$. In particular, if a new prime $q\equiv1\bmod8$ divides $rs_0-r_0s$, then

$$
\left(\frac{ss_0}{q}\right)=1\quad(q\nmid s),\qquad
\left(\frac{rr_0}{q}\right)=1\quad(q\mid s).
$$

At any odd prime of the norm $r^4+s^4$, the abscissa $r/s$ selects exactly one of the four reductions of $\zeta$. Thus all odd ideal valuations of $r-\zeta s$ are even except at the selected prime over each $p\mid d$. The determinant condition aligns those primes for the two pairs. At $\lambda=1-\zeta$, both valuations are one. Hence the quotient generates a square fractional ideal. Since the field has class number one, the quotient is a unit times a global square. The same two residues modulo 8 make the quotient $1\bmod\lambda^{11}$ locally, since $v_\lambda(8)=12$. Hensel's lemma and $v_\lambda(2)=4$ give a local square. A remaining nonsquare global unit would generate an unramified quadratic extension: it splits at the dyadic place, is unramified at every odd place, and the field is totally imaginary. The Hilbert class field theorem and class number one exclude it. [Discriminant and class group of $\mathbf Q(\zeta_8)$](https://www.lmfdb.org/NumberField/4.0.256.1) · [Ray class fields for the unit modulus, §28.4](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf#page=6)

At any split prime $q$, reduce the square at a branch $\zeta\mapsto t$ where $r-ts$ and $r_0-ts_0$ are both nonzero. Their ratio is a square. When $q$ divides the determinant the two vectors are nonzero proportional vectors modulo $q$, and a branch avoiding their common slope always exists. Its sign gives the displayed test.

For $(r_0,s_0)=(7,5)$ one has $d=1513=17\cdot89$. The primitive candidate $(r,s)=(450513271,3437)$ has the same coordinates modulo 24, and

$$
 5r-7s=24\cdot41\cdot1513^2,\qquad
 \left(\frac{5s}{41}\right)=-1.
$$

At 17 and 89 the denominator signs agree with the reference and $F/(2d)$ is a nonzero square modulo each prime. It is also a nonzero square modulo 41. At the odd primes of $rs$ the candidate passes the test that $2d$ be a square, and at the odd primes of $r^2-s^2$ it passes the corresponding test for $d$. The relative sign at 41 proves that its quartic cannot have the proposed kernel. The replay also checks 52 determinant-prime incidences and 858 nonzero reduction signs on actual represented pairs. To turn this test into integer abc one would still need to control the sizes and multiplicities of the primes on cases that pass. [Auxiliary prime replay](../scripts/moving_primes.gp)
