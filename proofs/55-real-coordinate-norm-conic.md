# When a Gaussian real coordinate can be a square

Let $b=227+256j$, $x=29^b$, $U=13x$ and $F=U^2+1$. The rational conic
$$
                        Z^2-FY^2=377
$$
has a rational point **if and only if every odd prime of odd valuation in $F$ is $1\bmod8$**. In particular, a finite set of twelve primes obstructs this conic on a set of indices $j$ of natural density greater than $90.46\%$.

The connection to the moving cofactor is exact. Suppose $p^2\mid F$ with $p$ an odd prime. Choose $\pi,\alpha\in\mathbf Z[i]$ such that $N(\pi)=p$ and $\alpha\pi^2=U+i$, and put $m=F/p^2$. There exists $w\in\mathbf Q(i)$ for which $\operatorname{Re}(\alpha w^2)$ is a **nonzero rational square** exactly when this conic has a rational point. On an obstructed row this rules out every rational Gaussian direction at once. The statement concerns the squareclass of $F$. The existence of $p$ requires no such real-coordinate square. The density below counts indices of the progression regardless of their square divisors.

## The norm equation

The determinant of the Gaussian integer basis $(\pi,\overline{\alpha\pi})$ is $-1$. Write $w=\pi X+\overline{\alpha\pi}Y$. Direct expansion gives
$$
 U\,\operatorname{Re}(\alpha w^2)
    =(UX+mpY)^2-mY^2 .
$$
Thus a nonzero square value exists precisely when $U$ is a rational norm from $\mathbf Q(\sqrt m)$. Indeed one can divide $w$ by the rational square root to prescribe real coordinate one, and $(X,Y)\mapsto(UX+mpY,Y)$ is invertible over $\mathbf Q$. Now $U=377(29^{(b-1)/2})^2$ and $F=mp^2$. Scaling rational coordinates gives the stated conic. Its projective model has no rational point at infinity since $v_2(F)=1$. [Gaussian change of basis](53-gaussian-orientations-and-pell-norms.md)

By Hasse–Minkowski, rational solubility is equivalent to the local Hilbert symbols $(F,377)_v$ all being $+1$. At the real place both arguments are positive. At 2, $377\equiv1\bmod8$ is a square unit. At 13 and 29, $F\equiv1\bmod\ell$ is a square unit by Hensel's lemma. At any remaining odd prime $q$, the symbol is $(377/q)^{v_q(F)}$. If $q\mid F$, then $U^2\equiv-1\bmod q$ and $U$ has exact order four. Hence $q\equiv1\bmod4$, and
$$
 (377/q)=(U/q)=(-1)^{(q-1)/4}.
$$
This gives precisely the test in the statement. In addition $U\equiv1\bmod16$, so $F/2\equiv1\bmod8$. The number of distinct obstructing primes on any one row is even. [MIT 18.782, Lectures 10 and 11 on Hilbert symbols and Hasse–Minkowski](https://ocw.mit.edu/courses/18-782-introduction-to-arithmetic-geometry-fall-2013/pages/lecture-notes/)

## How often twelve explicit primes obstruct the conic

Write $F=1+CA^j$, where $A=29^{512}$ and $C=169\cdot29^{454}$. For each prime $q$ below, $t$ is the order of $A$ modulo $q$, $a$ is the unique index modulo $t$ with $q\mid1+CA^a$, and $q^2\nmid A^t-1$.

| $q$ | 5 | 61 | 109 | 149 | 197 | 269 | 389 | 509 | 557 | 653 | 677 | 797 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $t$ | 1 | 3 | 27 | 37 | 49 | 67 | 97 | 127 | 139 | 163 | 169 | 199 |
| $a$ | 0 | 2 | 18 | 5 | 21 | 42 | 65 | 99 | 127 | 105 | 23 | 103 |

For each $k\ge1$ there is exactly one lift of $a$ modulo $tq^{k-1}$ at which $q^k\mid F$. Stepping by $tq^{k-1}$ multiplies $CA^j$ by $1+cq^k\bmod q^{k+1}$ with $q\nmid c$, so exactly one of the $q$ lifts works at the next power. Subtracting consecutive densities and summing over odd valuations gives $q/[t(q+1)]$. Passing from these periodic tests to densities is justified since the tail where $q^k\mid F$ has density $1/(tq^{k-1})$.

At 5 alone the odd-valuation density is $5/6$. The initial conditions at 61 and 109, respectively $j\equiv2\bmod3$ and $j\equiv18\bmod27$, are disjoint. Both towers are independent of the 5-tower by the Chinese remainder theorem. The exact density of their three-prime union is therefore
$$
  1-\tfrac16(1-61/186-109/2970)=123481/138105 .
$$
For each of the final nine columns $tq$ is coprime to every previous period support. Each multiplies the remaining density by $1-q/[t(q+1)]$. The resulting exact twelve-prime union has density
$$
 \frac{8951634090686986388731966176243573677}
      {9894724671242132632094676219478623600}
     =0.9046875368\ldots .
$$
This gives a lower bound for the lower natural density of all insoluble conics. The check verifies the periods, residue lifts and density using integer arithmetic, and separately compares the criterion with PARI's rational conic solver on small controls. [Arithmetic certificate](../scripts/benchmark_real_coordinate_conic.gp)

## Every finite list of local tests leaves a progression

For **every finite** set $S$ of primes $q\equiv5\bmod8$, there is a positive-density arithmetic progression of benchmark indices on which every $v_q(F)$ for $q\in S$ is even. To see this, temporarily use the off-progression exponent $b=3$. Its row factors exactly as
$$
             1+169\cdot29^6=2\cdot5^4\cdot80420113 ,
$$
where the last factor is prime and $1\bmod8$. For each $q\in S$ take $h_q=1+v_q(1+169\cdot29^6)$ and let $L$ be the least common multiple of the orders of $29$ modulo $q^{h_q}$. Omit $q=29$ if present, since it divides no row. For the other primes, each order divides $(q-1)q^{h_q-1}$, so $v_2(L)\le2$. Thus the simultaneous congruences $b\equiv3\bmod L$ and $b\equiv227\bmod256$ have a solution, since $227\equiv3\bmod4$. All exponents on the resulting progression reproduce those even valuations. If the set is empty after omitting 29, use $L=1$.

This leaves open the effect of all moving primes together. In particular it is consistent with the auxiliary conic having density zero of soluble rows, despite every finite set of tests leaving a positive-density progression.

## Odd-valuation primes outside every prescribed finite set

There are **infinitely many distinct primes $q\equiv5\bmod8$** occurring to odd valuation on the exact benchmark progression. More precisely, for every real $y\ge5$, the lower natural density of indices $j$ admitting such a $q>y$ is at least
$$
                             \frac{2}{3(y-1)} .
$$
On any exceptional row in this set the same prime has odd valuation in $m=F/p^2$. The density is over all indices $j$. The argument imposes no frequency assumption or conclusion about the exceptional rows.

On such a row $p^3\ge x^{9/4}>170x^2>F$, since $b\ge227$. Thus $v_p(F)=2$ exactly, and the odd-valuation prime $q$ is different from $p$.

Here is the finite-set version. Let $S$ be any finite set of primes $q\equiv5\bmod8$ containing 5. Discard 29, which never divides $F$. Put
$$
 R=\max_{q\in S,\ q\ne5}v_5\bigl(\operatorname{ord}_q(29^{512})\bigr),
$$
using zero for the empty maximum. The lower density of rows with an odd-valuation prime $q\equiv5\bmod8$ outside $S$ is at least $1/(6\cdot5^R)$.

At 5, $v_5(A-1)=1$ and every row is a hit. There is a unique class $j\bmod5^R$ with $v_5(F)\ge R+1$. Within this class the density of $v_5(F)=R+1+h$ is $(4/5)5^{-h}$ for $h\ge0$. The two parities thus have conditional densities $1/6$ and $5/6$.

The parity of the number of odd valuations in $S\setminus\{5\}$ is independent of the higher 5-adic digits within this class. To verify this without any restriction on Wieferich primes, for $q\in S\setminus\{5\}$ put $t_q=\operatorname{ord}_q(A)$ and $s_q=v_q(A^{t_q}-1)$. The condition $q^k\mid1+CA^j$ is empty or one congruence class modulo $t_q q^{\max(0,k-s_q)}$. The order formula follows by binomial lifting; it permits $s_q>1$. Its 5-part always divides $5^R$. After each valuation is truncated at height $k$, the Chinese remainder theorem therefore gives the stated independence. The upper density of the truncation error tends to zero as $k\to\infty$, since the displayed periods tend to infinity for each of the finitely many $q$. This argument also covers bounded valuations.

Whatever the parity contributed by the rest of $S$, the deep 5-adic digits make the total in $S$ odd on at least a sixth of the distinguished class. The total number of odd-valuation $5\bmod8$ primes in a full row is even. Each of these rows must therefore have another such prime outside $S$. This proves the finite-set bound. For the primes through $y$, $5^R\le(y-1)/4$, since $4\cdot5^{v_5(t_q)}$ divides $q-1$. This gives the asserted cutoff bound, including $R=0$.

For example $S=\{5,61,101\}$ has $R=2$. On $j\equiv85646\bmod114375$ the three valuations are $(3,1,0)$. On $j\equiv71921\bmod114375$ they are $(4,1,0)$. Every index in the second progression therefore has a further odd-valuation prime $5\bmod8$. For all eligible primes through $1000$ the maximum is still $R=2$, giving lower density $1/150$ for a prime above $1000$. Both checks use modular arithmetic without factoring the corresponding rows. [Arithmetic certificate](../scripts/benchmark_real_coordinate_conic.gp)

A different estimate proves that **more than $6.45\%$ of all indices, in lower natural density, have an odd-valuation prime $q>100000$ with $q\equiv5\bmod8$**. Start with 5 and just the primes through $y$ for which $5\nmid t_q$, omitting 13 and 29 which divide no row. For this set $R=0$, so its parity is odd on a set of density at least $1/6$. A further prime with $5\mid t_q$ can change that parity only on rows where it divides $F$. It never divides $F$ unless $(-1/C)^{t_q}=1\bmod q$, since the order-$t_q$ subgroup of $\mathbf F_q^\times$ is unique. If it does occur, its ordinary hits have density $1/t_q$. It follows that the lower density for a prime larger than $y$ is at least
$$
 \frac16-\sum_{\substack{q\le y,\ q\equiv5\bmod8,\ q\nmid 5C\\
                          5\mid t_q,\ (-1/C)^{t_q}=1\bmod q}}\frac1{t_q}.
$$
At $y=100000$ the sum has 208 terms. The checker verifies with rational arithmetic that the difference exceeds $129/2000$. This finite calculation makes no assumptions about valuation lifting at the 208 primes. [Exact cutoff computation](../scripts/benchmark_real_coordinate_conic.gp)

## A fixed square divisor with infinitely many different cofactor primes

The same argument works **within every fixed progression $j=g+hn$ with $h>0$ prime to 5**. Replace $A$ by $A^h$ and $C$ by $CA^g$. The initial 5-adic hit still holds and $v_5(A^h-1)=1$. All other periods still have 5-part dividing $5^R$. The finite-set and cutoff bounds therefore hold as lower densities relative to $n$ on that progression.

In particular, fix any odd prime $p\ne 5,13,29$ whose square divides some row. Those hits form one progression with step $h=\operatorname{ord}_{p^2}(A)$. If $5\nmid h$, then for each $y\ge5$ a proportion of lower density at least $2/(3(y-1))$ of its hits have an odd-valuation prime $q>y$, $q\equiv5\bmod8$, in $F/p^2$. This applies automatically for $p\not\equiv1\pmod5$, since $h\mid p(p-1)$. For fixed $p$ the size test $p^4\ge x^3$ cuts this infinite progression down to a finite initial segment.

Take $g=2299$, $h=2329$. Every one of these rows has $137^2\mid F_b$, and $\sqrt{F_b/137^2}$ has ordinary continued-fraction period nine. On this very progression **infinitely many distinct primes $q\equiv5\bmod8$ occur to odd valuation in $F_b/137^2$**. With the new $A,C$ the cutoff-$100000$ calculation has 195 terms and gives relative lower density greater than $0.06928$. Thus there are infinitely many instances with a prescribed prime square, exact period nine and provably varying cofactor primes. The fixed prime $137$ fails $137^4\ge x^3$ here. This example shows exactly where that size hypothesis is essential. [Period-nine progression](53-gaussian-orientations-and-pell-norms.md) · [Independent arithmetic checks](../scripts/benchmark_real_coordinate_conic.gp)

## What survives when the progression moves

Fix a finite set $S$ as above and $\eta>0$. There is an effective length $N_0(S,\eta)$ such that **every** interval of $N\ge N_0$ consecutive indices $n$ on **every** progression $j=g+hn\ge0$ with $h>0$ and $5\nmid h$ has at least $(1/(6\cdot5^R)-\eta)N$ rows with an exterior odd-valuation prime. In particular $g,h$ may change from one interval to the next.

Choose $k$ so that $\sum_{q\in S} q^{-k}<\eta/2$, omitting 13 and 29. For each $q$ put $t'=\operatorname{ord}_q(A^h)\mid t_q$, $s=v_q((A^h)^{t'}-1)$. If ordinary hits occur, write them as $n=a+t'\ell$. Their valuations are constant if the first one has valuation less than $s$. Otherwise the subgroup generated by $(A^h)^{t'}$ modulo $q^{s+k}$ is the entire group of units congruent to $1\bmod q^s$, by binomial lifting. Exactly one class of $\ell\bmod q^k$ has valuation at least $s+k$. Removing that class leaves the exact valuation parity periodic modulo $t'q^k$. This applies also at 5, where $s=1$. The density cost of removing all uncertain classes is at most $\sum q^{-k}$. The surviving odd parities in $S$ certify an exterior prime and have common period dividing $M=\operatorname{lcm}_{q\in S}(t_q q^k)$ on every such progression. Their count in any interval differs from the period density times $N$ by at most $M$. One may take $N_0=\lceil 2M/\eta\rceil$.

The size test leaves too short an interval for this conclusion at fixed $p$. At a square hit the group generated by 13 and 29 modulo $p$ has at most $4\operatorname{ord}_p(29)$ elements, and it contains $\gg(\log p)^2$ distinct positive products $13^u29^v<p$. Therefore $\operatorname{ord}_{p^2}(A)\ge\operatorname{ord}_p(29)/512\gg(\log p)^2$. The size test requires $0\le j\le ((4/3)\log p/\log29-227)/256$. For each sufficiently large $p$ this interval contains at most one square hit, its first. Moreover each row admits at most one qualifying $p$, since two such prime squares would have product at least $x^3>F$. Transferring a density estimate to qualifying rows requires information across first hits of different primes. [First square hits](18-first-square-hit.md) · [Subgroup and order bounds](52-quadratic-sparse-positions.md)

## A fifth-power test on the first hit

The fixed trace gives one congruence that does apply individually to first hits. Let $p\equiv1\bmod20$ be a prime dividing any row. If $13\cdot29^3$ is a non-fifth-power modulo $p$, then $v_5(F)=1$ on every row hit by $p$. Thus the conic is insoluble, and a second prime $q\equiv5\bmod8$ has odd valuation in $F$. Both conclusions persist in $F/p^2$ on any square hit. This implication also covers the size-qualified first hit if it exists. In fact every exceptional row is already the first occurrence of $p$ even modulo $p$. [First-hit theorem](18-first-square-hit.md)

The five values of $F\bmod25$ for $j=0,1,2,3,4\bmod5$ are $15,0,10,20,5$. Thus $25\mid F$ would imply $j\equiv1\bmod5$ and $b\equiv3\bmod5$. Then $13\cdot29^3$ would have the same fifth-power class modulo $p$ as $U=13\cdot29^b$. Since $U^4=1\bmod p$, $U^5=U\bmod p$, a contradiction. The second prime follows from the even parity of the number of such odd valuations.

More precisely, if 29 generates the group of fifth-power classes modulo $p$, define $c_p\bmod5$ by $13\equiv29^{c_p}$ in that group. Every hit has $j\equiv-2-c_p\bmod5$. For example, 101 and 941 both have $c_p=1$. Their respective first square hits are $j=712$ and $125732$, both $2\bmod5$. These finite examples fail the size inequality. The frequency of the fifth-power obstruction among qualifying first hits is open. [Exact modular computations](../scripts/benchmark_real_coordinate_conic.gp)

Among **all rational primes**, the two conditions $p\equiv1\bmod20$ and $13\cdot29^3$ a non-fifth-power modulo $p$ have prime density $1/10$. Indeed $K=\mathbf Q(\zeta_{20})$ has degree eight. The polynomial $T^5-13\cdot29^3$ is Eisenstein at each prime above 13, which is unramified in $K$. Its splitting field over $K$ therefore has degree five. In the Galois extension over $\mathbf Q$, exactly the four nonidentity elements above the identity of $\operatorname{Gal}(K/\mathbf Q)$ give the two conditions. Chebotarev gives $4/(8\cdot5)$. This calculation makes no incidence assumption about the benchmark sequence. [Kummer theory](https://kskedlaya.org/cft/sec_Kummer_theory.html) · [Chebotarev density theorem, MIT 18.785, Lecture 28](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf#page=6)

## Prescribing an odd residue class before the first hit

Fix any odd integer $M\ge1$ and a residue $a\bmod M$. There is an explicit set of primes of natural density $1/(2M^2)$ among all rational primes for which **every** hit $p\mid 1+169\cdot29^{454+512j}$ has $j\equiv a\pmod M$. This includes the first square hit whenever it exists. Discard primes dividing $2\cdot13\cdot29M$. Impose the following three conditions on $p$:

1. $p\equiv1\pmod{4M}$.
2. The class of $29$ generates $\mathbf F_p^\times/(\mathbf F_p^\times)^M$.
3. $13\cdot29^{227+256a}$ is an $M$th power modulo $p$.

At a hit $13\cdot29^{227+256j}$ is a fourth root of unity. Every fourth root of unity is an $M$th power since $M$ is odd. Dividing by the power in condition 3 gives $M\mid256(j-a)$, hence $M\mid j-a$.

For the density, put $K=\mathbf Q(\zeta_{4M})$. If $13^u29^v$ is an $M$th power in $K$, its unique real $M$th root belongs to $K$ because $\mu_M\subset K$. The real field generated by this root is Galois over $\mathbf Q$ as a subfield of an abelian extension. Each conjugate is therefore real, and the uniqueness of the real root makes it rational. Valuations at 13 and 29 give $M\mid u,v$, including when these primes divide $M$. Hence Kummer theory gives $(\mathbf Z/M)^2$ over $K$ after adjoining the two roots. There are exactly $\varphi(M)$ allowable Frobenius elements in this subgroup. The coordinate at 29 is a generator and uniquely prescribes the coordinate at 13. The set is stable under conjugation since both symbols are raised to the same invertible power. Chebotarev gives $\varphi(M)/(M^2\varphi(4M))=1/(2M^2)$. Distinct classes $a$ give disjoint sets. [Kedlaya, §1.2, Kummer pairing](https://kskedlaya.org/cft/sec_Kummer_theory.html) · [Stevenhagen and Lenstra, Chebotarev density theorem](https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf#page=3)

For each $y\ge5$, the finite-set parity proof above gives at least one index where the number of odd valuations at primes $q\le y$, $q\equiv5\bmod8$, is odd. Freeze the exact valuation at each such $q\ne13,29$ by fixing $j$ modulo the order of $29^{512}$ modulo $q^{v_q(F)+1}$. These orders are odd: $v_2(q-1)=2$ and $512$ is divisible by four. Their least common multiple is an odd $M$ and supplies a class $a$. Every hit in its prime set therefore has another odd-valuation prime $q>y$, $q\equiv5\bmod8$. This persists on removing a square, and on a size-qualified row the new prime differs from $p$ since $v_p(F)=2$. The density is measured before imposing a hit or the size cutoff.

For $y=101$ one can take $M=15$ and the six classes $a\bmod5\in\{0,3,4\}$, $a\bmod3\in\{0,1\}$. On these classes 5 divides exactly once. Primes 13 and 29 never divide, 37 and 53 have no hits, 61 requires $j\equiv2\bmod3$, and 101 requires $j\equiv12\bmod25$. The six sets together have prime density $1/75$. In the class $a=0$, primes 30781, 51241 and 84121 have first square-hit indices 169271415, 147378960 and 813026955 respectively. All three are below the required prime size at those indices. [Exact orders and square hits](../scripts/benchmark_real_coordinate_conic.gp)
