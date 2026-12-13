# Odd-valuation primes outside a growing cutoff on the unrestricted rows

Put $A=29^{512}$, $C=169\cdot29^{454}$, and $F_j=1+CA^j$ for $j\ge0$. For a finite prime set $S$, remove the full powers of $5$ and the primes of $S$, writing

$$
 U_S(j)=\frac{F_j}{5^{v_5(F_j)}\displaystyle\prod_{q\in S\setminus\{5\}}q^{v_q(F_j)}}.
$$

For every $k\ge1$, **$U_S(j)$ is uniformly distributed in $(\mathbf Z/5^k\mathbf Z)^\times$**, both on every progression of indices with step prime to 5 and conditionally on any prescribed value $v_5(F_j)=s\ge1$ there. Densities here are natural densities relative to the indicated progression or condition.

There is a uniform statement with primes varying as the interval grows. In any $N$ successive terms of **any** progression $j=g+hn$, with $g\ge0$, $h>0$, $5\nmid h$, put $y=\lfloor (\log N)(\log\log N)/20\rfloor$, using natural logarithms. On $(1/2+o(1))N$ of these terms, the number of primes

$$
 q>y,\qquad q\equiv 2,3\pmod 5,\qquad v_q(F_j)\text{ odd}
$$

is odd. The error is uniform in the starting point and step. All such primes are $1\bmod4$, hence $13$ or $17\bmod20$. The parity is unchanged on dividing by any square divisor of $F_j$. Thus a qualifying square prime on one of these rows leaves a prime of the indicated kind in its unrestricted cofactor. This measures all rows in the interval. By [Note 00](00-effective-abc.md), the total number of qualifying rows is finite, so their proportion tends to zero as the interval length grows.

## Removing a finite set of complete prime powers

Since $A\equiv16\pmod{25}$ and $C\equiv-1\pmod5$, every row is divisible by 5. Put $f(j)=F_j/5$. For distinct nonnegative indices,

$$
 v_5(f(i)-f(j))=v_5(i-j).
$$

Indeed the difference before division by 5 is a unit times $A^{|i-j|}-1$, whose valuation is $1+v_5(i-j)$. For an odd prime $p$, raising a unit congruent to $1\bmod p$ to a power prime to $p$ preserves the valuation of its difference from one, and raising to the power $p$ increases that valuation by one. Both assertions follow by binomial expansion. Hence $f$ permutes the residues modulo every power of 5.

Fix $H\ge1$ and truncate each $v_q(F_j)$, for $q\in S\setminus\{5\}$, at $H$. The primes 13 and 29 never divide a row, and $v_2(F_j)=1$. For every other such $q$, the truncated value has a period dividing $\operatorname{ord}_{q^H}(A)$. The 5-part of this order divides $5^{a_q}$ with $a_q=v_5(q-1)$, by Euler's theorem. Fix $j$ modulo a common multiple $L$ of the prime-to-5 parts of these periods, taking $L$ prime to 5. Inside this class a truncated valuation depends at most on $j\bmod5^{a_q}$.

Let $w(j)$ be the reciprocal, as a 5-adic unit, of the product of the truncated prime powers. Whenever $i\equiv j\bmod5^r$ in the fixed class modulo $L$,

$$
                         w(i)\equiv w(j)\pmod{5^{r+1}}.
$$

For $a_q\le r$ the two exponents coincide. For $a_q>r$ the prime $q$ itself is $1\bmod5^{r+1}$. This includes the primes $1\bmod5$ whose divisibility periods can contain arbitrarily high fixed powers of 5. If $v_5(i-j)=r$, then

$$
 f(i)w(i)-f(j)w(j)=(f(i)-f(j))w(i)+f(j)(w(i)-w(j))
$$

has valuation exactly $r$. The truncated product therefore permutes all $5^k$ outputs on the class modulo $L$, by the Chinese remainder theorem. The same holds after restricting to an initial progression of 5-free step, using the least common multiple of its step and $L$.

For fixed $q$, the exceptional indices $v_q(F_j)>H$ are empty or one congruence class modulo $\operatorname{ord}_{q^{H+1}}(A)$. This order tends to infinity since bounded orders would force a fixed positive power of $A$ to equal one in the integers. Their relative upper density on any fixed progression therefore tends to zero as $H\to\infty$. Summing over the finite set gives uniform distribution on $\mathbf Z/5^k\mathbf Z$ for the actual integer $F_j/(5\prod_{q\in S\setminus\{5\}}q^{v_q(F_j)})$. This integer has 5-adic valuation $s-1$ precisely when $v_5(F_j)=s$. For each unit $u\bmod5^k$, the joint condition $v_5(F_j)=s,\ U_S(j)\equiv u\bmod5^k$ has relative density $5^{-(s+k-1)}$, by applying the result modulo $5^{s+k-1}$. The density of $v_5(F_j)=s$ is $4/5^s$. Summing over $s$, or dividing these two densities, proves the assertion about units. At higher precision, the exterior product is a non-fifth-power modulo 25 on exactly four fifths of the rows. Hence on at least four fifths there is an exterior prime $q$ whose residue is a non-fifth-power modulo 25 and whose valuation is prime to five. This follows because the fifth-power subgroup of the cyclic unit group modulo 25 has order four.

## Uniformity when the removed primes change with the interval

Fix $k\ge1$. Let $N$ grow, take any interval of $N$ terms on any $j=g+hn$ with $5\nmid h$, and let $S$ be **any** set of at most $(2/5)\log N$ primes. It may depend on the interval and there is no bound on the sizes of its primes. For each unit $u\bmod 5^k$,

$$\#\{j\text{ in the interval}: U_S(j)\equiv u\pmod{5^k}\}
=\frac{N}{4\cdot5^{k-1}}+o_k(N). \tag{1}$$

The error is uniform in the interval, the step and $S$. We prove (1) by orthogonality of characters on the finite unit group. For a nontrivial character $\chi$ let $5^c$, $1\le c\le k$, be its conductor, and put $Z_\chi(j)=\chi(F_j/5^{v_5(F_j)})$.

**A progression sum.** On $M\ge1$ consecutive terms of an index progression whose step has 5-adic valuation $a<c$, the sum of $Z_\chi$ is $O_k(\log(2M))$, uniformly in both the start and the step. The isometry of $f=F_j/5$ shows that its values lie in one disk modulo $5^a$ and enumerate all lifts of that disk once per period. If this disk has constant valuation $s<a$, its normalized values modulo $5^c$ run once through a single unit coset modulo $5^{a-s}$ in each block of length $5^{c-a+s}$. A character of conductor $5^c$ sums to zero there, since it is nontrivial on the kernel of reduction modulo $5^{c-1}$. The leftover block has length at most $5^c$. In the zero disk, divide $f$ by $5^a$ to obtain an isometry of the progression parameter. At each valuation $s\ge0$, specifying the normalized unit modulo $5^c$ gives one residue class modulo $5^{s+c}$ per unit. Complete blocks again cancel. Individual residue counts in an interval differ from their means by at most one, so each valuation costs at most $4\cdot5^{c-1}$. All valuations $s\ge\lceil\log_5 M\rceil$ occupy at most one position altogether. This proves the bound, including $c=1$.

**Local factors.** Absorb the first index into $g$ and write $B=A^h$, $D=CA^g$. A removed prime $q\ne5$ contributes $\chi(q)^{-v_q(F_j)}$. The contribution at 2 is constant, and 13 and 29 never divide $F_j$. Omit primes with $\chi(q)=1$. Every other $q$ satisfies $v_5(q-1)<c$, because $q\equiv1\pmod{5^c}$ would force $\chi(q)=1$.

For an odd remaining prime let $m=\operatorname{ord}_q(B)$ and $E=v_q(B^m-1)$. Ordinary hits occupy at most one class modulo $m$. If a hit occurs with valuation below $E$, that valuation is constant on the class. Otherwise all hits there have valuation at least $E$, and for each $s\ge1$ the condition $v_q(F_j)\ge E+s$ occupies exactly one class modulo $mq^s$. Indeed $B^m$ has order $q^s$ modulo $q^{E+s}$ by binomial lifting and generates every unit congruent to one modulo $q^E$. These assertions allow arbitrarily large $E$ as the progression varies.

Truncate the valuation at $E+r$. The resulting factor equals 1 plus a sum of at most $r+1$ single-class indicators weighted by the successive changes of the character value at the ordinary hit and at $E+1,\ldots,E+r$. Each change has absolute value at most two. The total coefficient weight is at most $3+2r$, independently of $q,E$. A discrepancy from the untruncated factor occurs at most $N/q^{r+1}+1$ times. Intersections of the resulting classes are empty or single progressions. Their index steps have 5-adic valuation at most $c-1$, because $m\mid q-1$, $q\ne5$, and the original $h$ is prime to 5. Thus the progression sum bound applies on each intersection.

Put $z=\sqrt{\log N}$. Use $r=2+\lfloor(\log N)^{1/4}\rfloor$ at primes $q\le z$, and $r=2$ otherwise. The total proportion of positions with any truncation error is at most

$$\sum_{n\ge2}n^{-3-\lfloor(\log N)^{1/4}\rfloor}+\sum_{n>z}n^{-3}+\#S/N=o(1).$$

The expanded product has total coefficient weight at most $7^{\#S}(7+2(\log N)^{1/4})^{\lfloor z\rfloor}$. Multiplying by $O_k(\log(2N))$ gives $N^{(2/5)\log 7+o(1)}=o(N)$. This proves (1). For $k=1$ and the quadratic character the progression sum used here has the explicit bound $4\lceil\log_5 M\rceil+1$ on every progression of step prime to 5. [Exact finite character and residue checks](../scripts/benchmark_exterior_units.py)

The same bound permits correction by *arbitrary integer powers*. In (1) one may replace the removed factor $q^{-v_q(F_j)}$ by $q^{-d_q v_q(F_j)}$ modulo $5^k$, with an integer $d_q$ chosen separately at each prime in $S$. Use $\chi(q)^{-d_q}$ in the indicator expansion. A nontrivial local factor still requires $v_5(q-1)<c$, and each change still has absolute value at most two.

The precision can also grow. Uniformly for $5^k\le N^{1/10}$ the total variation distance of the corrected exterior unit from the uniform distribution on $(\mathbf Z/5^k\mathbf Z)^\times$ tends to zero. To see this, truncate the exponents at all primes of $S$ once, irrespective of the character. The modified and actual values differ on $o(N)$ rows by the same exceptional-set bound. For the modified distribution each nontrivial Fourier coefficient, normalized by $N$, is at most $O(5^k\log(2N))N^{-1+(2/5)\log7+o(1)}$, with an absolute implied constant from the disk count. Fourier inversion bounds the error per residue by that same quantity. The sum over residues is at most $N^{-1+1/5+(2/5)\log7+o(1)}=o(1)$. Coupling back the exceptional $o(N)$ rows proves the claim. For fixed $k$, (1) also gives the asymptotic frequency of each individual residue.

## Distinct primes beyond a growing cutoff

Set $y=\lfloor(\log N)(\log\log N)/20\rfloor$ and let $S$ contain every prime through $y$ and any further $\lfloor(\log N)/16\rfloor$ primes. For large $N$ this satisfies the budget in (1). To see that $\pi(y)\le6y/\log y$ eventually, observe that each prime in $(2^{i-1},2^i]$ divides $\binom{2^i}{2^{i-1}}\le2^{2^i}$, and summing through the next power of two gives $\sum_{q\le y}\log q\le4(\log 2)y$. Split at $\sqrt y$ to obtain the displayed bound. Thus $\#S\le(3/10+1/16+o(1))\log N$.

The quadratic character of $U_S(j)$ records the parity of the number of primes outside $S$ that are $2,3\bmod5$ and have odd valuation. By (1) this parity is odd on $(1/2+o(1))N$ rows. Each odd prime dividing $F_j=1+(13\cdot29^{227+256j})^2$ is $1\bmod4$. These witnesses are therefore $13$ or $17\bmod20$. Dividing individual rows by any square divisor preserves their odd valuations.

In particular fix $\eta>0$. **Any selection of at least $(1/2+\eta)N$ rows in the interval contains, collectively, more than $\lfloor(\log N)/16\rfloor$ distinct such primes above $y$**, for all sufficiently large $N$. Otherwise remove that selection’s entire list in $S$. All its rows then have even parity, contradicting (1). This conclusion concerns the union of prime factors across the selected rows. It supplies no density estimate for indices supporting a size-qualified $p^2$.

**Rank of the squareclasses.** Let $I$ be the selected rows, and form the binary matrix with rows $j\in I$ and columns the primes $q>y$, $q\equiv13,17\pmod{20}$ dividing at least one of these rows. Its entries are $v_q(F_j)\bmod2$. The rank is **greater than $\lfloor(\log N)/16\rfloor$**. Otherwise the sum of all columns would be a sum of at most that many basis columns. Remove their primes in addition to the primes through $y$. Every row in $I$ would then have even exterior parity, contradicting (1). Row rank equals column rank, so this gives independent squareclasses after projecting onto the indicated primes. It holds after division by an arbitrary square on each row.

As a finite control, the first 2,048 benchmark rows have 131 nonzero columns at $1000<q\le20000$ in the two residue classes. Their binary rank is 129. On the first 2,048 rows of $j=2299+2329n$, where $137^2$ divides every $F_j$, the same interval of primes gives 125 nonzero columns of rank 125. The checker uses modular exponentiation to distinguish odd valuations and binary elimination for the rank. The fixed prime 137 falls below the size cutoff on this progression. [Rank calculation](../scripts/benchmark_exterior_units.py) · [Square-hit progression](55-real-coordinate-norm-conic.md#a-fixed-square-divisor-with-infinitely-many-different-cofactor-primes)

The full-support dyadic rank bound and its application to sparse sets of exceptional rows are given in [Note 50](50-squareclasses-and-common-divisors.md).

There is a corresponding fifth-power rank statement on any selection of at least $(1/5+\eta)N$ rows. Use the primes $q>y$ whose unit residue modulo 25 is a non-fifth-power, and entries $v_q(F_j)\bmod5$. Choose a character $\chi$ of order five modulo 25 and identify its values with $\mathbf F_5$ additively. The character of the exterior product is a sum of columns weighted by the nonzero discrete logarithms of $\chi(q)$. If the rank were at most $\lfloor(\log N)/16\rfloor$, express this sum in a basis of that size. The integer powers $d_q$ at the basis primes cancel the corresponding linear combination. The resulting character would be trivial on every selected row. Equidistribution of the corrected product puts its trivial value on only $(1/5+o(1))N$ rows. This rank survives deletion of arbitrary *fifth* powers. The binary rank is the one applicable to deletion of the benchmark square.

## What can be forced at the same time

For every fixed cutoff $y\ge5$, the parity count above $y$ is odd on **exactly one half** of each index progression with 5-free step, even after prescribing $v_5(F_j)$. Thus at least one such prime occurs on a set of lower density at least one half. This differs from the earlier estimate for primes $5\bmod8$, obtained from the parity of that separate set. [The conic and its parity test](55-real-coordinate-norm-conic.md)

For any integer $t\ge1$, any threshold $y$, and any initial progression of 5-free step, some subprogression, still of 5-free step, has $t$ distinct primes $q_i>y$, $q_i\equiv 13,17\bmod20$, all of odd valuation on every row. Given finitely many fixed witnesses, include them in $S$, as well as all primes through $y$. Choose one row with a new witness $q$ and freeze its exact valuation $v$ by fixing the index modulo $\operatorname{ord}_{q^{v+1}}(A)$. This step is coprime to five, so induction applies. Another application of equidistribution on the final progression permits any prescribed $v_5(F_j)$ and exterior unit modulo $5^k$. Primes occurring to odd valuation survive removal of every square factor.

As one explicit example, every

$$
 j\equiv7\,207\,477\,343\,709\,579\,727\pmod{25\,381\,842\,388\,966\,727\,293}
$$

has $v_{137}(F_j)=2$ and $v_{197}(F_j)=v_{557}(F_j)=v_{653}(F_j)=1$. The four local residues and sufficient periods are respectively $(2299,319073),(21,9653),(127,77423),(105,106439)$. The normalized nonzero residues at the four primes are $117,125,434,417$. The step is coprime to 5, so on at least half the rows of this same progression there is another odd-valuation prime beyond any prescribed cutoff. The square at 137 misses the size requirement. The restriction on the progression step matters. For $j\equiv0\bmod5$, $F_j\equiv15\bmod25$, so $F_j/(2\cdot5)\equiv4\bmod5$. The number of exterior odd-valuation nonresidues above 5 is even on every such row.

## Prescribing an index class at a first hit, including even moduli

Fix $M\ge1$ and $a\bmod M$. Put $L=512M$ and $b_a=227+256a$. There is an explicit set $\mathcal P_{M,a}$ of primes of natural density at least $1/(8L^2)$ among all rational primes such that every hit $p\mid F_j$ of a member has $j\equiv a\pmod M$. For fixed $M$ these sets are pairwise disjoint. The sharper density $1/(2M^2)$ for odd $M$ is proved in the earlier odd-modulus theorem. [Note 55](55-real-coordinate-norm-conic.md#prescribing-an-odd-residue-class-before-the-first-hit)

Omit primes dividing $2\cdot13\cdot29M$. Require $p\equiv1\pmod{4L}$ and, in $\mathbf F_p^\times/(\mathbf F_p^\times)^L$, require that the class of 29 have order $L/2$ and the class of $13\cdot29^{b_a}$ be trivial. At a hit $13\cdot29^{227+256j}$ is a fourth root of unity. Every fourth root is an $L$th power because $4L\mid p-1$. Dividing the two classes gives $256M=L/2\mid256(j-a)$, as required. The same calculation with two prescribed residues proves disjointness.

Let $K=\mathbf Q(\zeta_{4L})$ and $E=K(13^{1/L},29^{1/L})$. If $13^u29^v$ is an $L$th power in $K$, its positive real $L$th root $r$ belongs to $K$ since $\mu_L\subset K$. Complex conjugation commutes with every automorphism of $K/\mathbf Q$, so all conjugates of $r$ are real and belong to $\{r,-r\}$. Hence $r^2\in\mathbf Q$ and $L\mid2u,2v$. In additive coordinates on $\mu_L$, the vector $(-2b_a,2)$ therefore annihilates all Kummer relations. The Kummer pairing realizes it in $\operatorname{Gal}(E/K)$. Conjugation by an automorphism of $E/\mathbf Q$ multiplies both coordinates by its cyclotomic unit, since the radicands are rational. Every unit modulo $L/2$ lifts to a unit modulo $4L$, so this orbit has exactly $\varphi(L/2)$ elements. The two residue conditions describe precisely this conjugacy class over primes splitting in $K$. Chebotarev gives density $\varphi(L/2)/[E:\mathbf Q]$. Now $[E:K]\le L^2$ and $\varphi(4L)=8\varphi(L/2)$, proving the bound. [Kummer pairing](https://kskedlaya.org/cft/sec_Kummer_theory.html) · [Lenstra, Theorem 3.1](https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf#page=3)

For any fixed $t,y$, choose $t$ distinct primes $q>y$, each $13$ or $17\bmod20$, on a progression where each has a prescribed odd valuation, as constructed above. Those exact valuations depend only on an index class $a\bmod M$. Every square hit by a prime of $\mathcal P_{M,a}$ retains those odd valuations after its square is removed, including at a size-qualified first hit. The same argument transfers independence across different prime sets. Fix $r,y$. The binary rank result gives $r$ rows and $r$ primes above $y$ with invertible valuation minor, by taking a sufficiently long interval. Freeze the exact valuations at these primes on each row, using one common multiple $M$ of the periods $\operatorname{ord}_{q^{v+1}}(A)$. The resulting $r$ residues are distinct. A size-qualified first hit from each of their $r$ prime sets would therefore give cofactor squareclasses of projected rank $r$. These are densities of candidate primes. Existence of size-qualified hits in the sets remains open.

For a concrete example take $M=10$, $a=8$ and $p=1{,}296{,}547{,}841$. This prime belongs to $\mathcal P_{10,8}$ and its first ordinary and square hits have indices $891{,}958$ and $1{,}195{,}135{,}393{,}836{,}598$. Every hit has $j\equiv3\pmod5$, hence $F_j\equiv20\pmod{25}$ and $F_j/10\equiv2\pmod5$. Among the primes through 136 congruent to 13 or 17 modulo 20, the prime 13 divides no row and $17,37,53,73,97,113$ have no ordinary hits. Every such hit therefore has an odd-valuation prime $q\ge137$ in one of those classes. At the displayed first square hit, $q=43{,}913$ and $p$ have valuations one and two, respectively. The square at $p$ misses the benchmark size cutoff.

An explicit witness that requires an even index modulus is $q=879{,}617$. The order of $A$ modulo $q$ is $1718$ and its sole ordinary hit residue is $1474\bmod1718$. Its valuation is exactly one on $j\equiv1474\pmod{1718q}$. Every $q$-hit is even, so every odd-step index progression contains rows without this witness.

The arithmetic checker verifies both first-hit indices by multiplicative orders, the first square lift and the exterior valuations. It also checks a second example with $M=2$ and $p=36{,}261{,}889$. [Exact first-hit controls](../scripts/benchmark_exterior_units.py)

### Full unit after deleting the candidate prime square

Fix a finite removed set $S$, a precision $5^k$, a valuation $v_5(F_j)=s$ and a desired exterior unit $u$. On the progression carrying any prescribed fixed witnesses above, choose one row with that valuation and unit. Fix its valuations at $S$ by their prime-power periods and its index modulo $5^{s+k-1}$ by the isometry of $F_j/5$. Enlarge the common modulus $M$ to a multiple of $5^k$. Every candidate in the resulting prime set has $p\equiv1\pmod{5^k}$. Omit the finitely many $p\in S$. At every square hit, dividing by $p^2$ then preserves the full unit $u\bmod5^k$.

For example, Note 55 at $M=25$, $a=12$ gives a candidate set of prime density $1/1250$. Every hit has $F_j/10\equiv11\pmod{25}$ since $F_{12}\equiv110\pmod{250}$ and 25 is a period modulo 250. At a square hit $F_j/(10p^2)\equiv11\pmod{25}$ as well. The fifth powers among units modulo 25 are $1,7,18,24$. Direct residues exclude all possible odd row primes between 5 and 61. The cofactor thus has a prime $q\ge61$ outside those four unit classes with $5\nmid v_q$. The prime $p=101$ belongs to this set since $13^4\equiv29^4\equiv79\pmod{101}$ and 79 has order 25. Its first square hit is $j=712$, where $v_{101}(F_j)=2$ and $v_{269}(F_j)=1$. This square misses the size requirement. [Exact orders and residues](../scripts/benchmark_exterior_units.py)

The size-qualified primes through $X$ number $O(\log X)$. Indeed $p\le X$ forces $227+256j\le4\log X/(3\log29)$, and each eligible index has at most one qualifying prime since $x^3>1+169x^2$. The positive prime densities above do not bound their incidence within this sparse set. [First-hit window](18-first-square-hit.md)

## Two base-$p$ digits at any size-qualified hit

Let $U=13\cdot29^b$, $b=227+256j$, and let $p^2\mid U^2+1$ with $29^{3b}\le p^4$. This is already the first occurrence of $p$ modulo $p$ by Note 18. Put $s=(U^2+1)/(2p^2)$. The prime satisfies $p\equiv1\pmod4$. The size bound gives $1\le s\le85p^{2/3}<p$, since already $p\ge29^{681/4}>85^3$. For the least nonnegative representative one therefore has the equality
$$
 U^{p-1}\bmod p^4=1+s p^2+(p-s)p^3.
$$
Indeed $(p-1)/2$ is even, so $U^{p-1}=(1-2sp^2)^{(p-1)/2}\equiv1+s p^2-s p^3\pmod{p^4}$. The digits at $p^2$ and $p^3$ determine the entire cofactor $2s$. In particular $p^3\nmid U^{p-1}-1$. It is impossible for both $13^{p-1}$ and $29^{p-1}$ to be $1\bmod p^3$ at a qualifying prime. If both are $1\bmod p^2$, at least one of the two differences from one has valuation exactly two. This yields a pointwise test even with arbitrarily moving cofactor primes. [Note 00](00-effective-abc.md) gives a uniform bound when the size inequality holds. [First occurrence and the size window](18-first-square-hit.md) · [Lean binomial congruence](../lean/BenchmarkSquareHit.lean) · [Exact digit checks](../scripts/benchmark_exterior_units.py)

In the complementary case $q_p(29)\ne0$, put $q_p(a)=(a^{p-1}-1)/p\bmod p$. Note 18 gives $q_p(13)=-bq_p(29)$. For any integers $u,v$, interpreting negative powers as modular inverses, $(13^u29^v)^{p-1}\equiv1\pmod{p^2}$ holds precisely when $v-bu\equiv0\pmod p$. Thus the exponent lattice is $\mathbf Z(1,b)+\mathbf Z(0,p)$. A vector independent of $(1,b)$ satisfies $p\le|v-bu|\le\sqrt{1+b^2}\sqrt{u^2+v^2}$. Since $p\ge29^{3b/4}>1+b^2$ in this family, its only shortest vectors are $\pm(1,b)$. This identifies the size and direction of the single short relation at a putative exceptional prime.

The same relation gives a sharp height cutoff in the regular case. Among positive integers supported on $\{13,29\}$ which are not powers of $U$, the least one with multiplicative order prime to $p$ modulo $p^2$ is
$$
 B=13^{\lceil p/b\rceil}29^{b\lceil p/b\rceil-p}.
$$
Indeed $v-bu=kp$ for its nonnegative exponent pair. If $k\ge1$ the integer is at least $29^p$. For $k=-h<0$ its minimum is attained at $u=\lceil hp/b\rceil$. At $h=1$ this gives $B$. For $h\ge2$ the integer is at least $13^{2p/b}>B$, since $p>2b^2$ and $B\le13^{p/b+1}29^{b-1}$. Also $13^{2p/b}<29^p$. Thus $\log B=(p/b)\log13+O(b)$. Modulo $p^3$, **every** positive integer strictly between $1$ and $B$ supported on $\{13,29\}$ has order divisible by $p$. For a power $U^n<B<U^p$ this follows from $1\le n<p$ and the nonzero digit $s$ at $p^2$. For the other integers it already holds modulo $p^2$. The numerical controls exhaust all the integers through $B$ at five smaller pairs $(p,b)$ satisfying the regularity and order hypotheses. [Exact order checks](../scripts/benchmark_exterior_units.py)

The cofactor imposes a second order condition, at a different modulus. For any divisor $d>1$ of $s$ let $n_d=\operatorname{ord}_d(29^4)$. For $z=13^u29^v$ one has $z^4\equiv1\pmod d$ precisely when $n_d\mid v-bu$, since $U^4\equiv1\pmod d$. Meanwhile $z^{p-1}\equiv1\pmod{p^2}$ precisely when $p\mid v-bu$. As $n_d\le\varphi(d)<p$, both hold precisely when $pn_d\mid v-bu$. The same minimum argument with $p$ replaced by $pn_d$ gives the least independent positive integer satisfying both,
$$
 B_d=13^{\lceil pn_d/b\rceil}29^{b\lceil pn_d/b\rceil-pn_d}.
$$
The integer $29^{n_d}$ already has fourth power one modulo $d$, yet its order modulo $p^2$ is divisible by $p$. As a control, the actual first square at $p=1{,}296{,}547{,}841$ has $d=43{,}913$ to valuation one, $n_d=5{,}489$, and $q_p(29)=817{,}399{,}457$. Both divisibility tests apply to this example, while its late first square falls outside the size hypothesis of the minimum argument. [Simultaneous order calculations](../scripts/benchmark_exterior_units.py)

This height increase persists when every cofactor prime can change. Let $d$ be the product of the odd-valuation primes of $U^2+1$ above $\sqrt{\log b}$. Note 48 gives $d\ge b^{2-o(1)}$ for $b\to\infty$, and $d\mid s$ on a qualifying row. Because $29^{4n_d}\equiv1\pmod d$, the same $d$ divides the values $1+169\cdot29^{2j}$ at $j=b$ and $j=b+2n_d$. The uniform two-row gcd estimate of Note 50 gives $\log d=o(\sqrt{n_d})$ as $d\to\infty$. Consequently, along any unbounded sequence of regular qualifying rows,
$$
 \frac{\log B_d}{(p/b)(\log b)^2}\longrightarrow\infty.
$$
This is a lower bound for a simultaneous independent relation. Finiteness would require a source of such a relation below the bound, or a separate restriction on the first lift. [Single-row cofactor mass](48-primes-in-a-single-cofactor.md#sieve-bound-and-the-squarefree-kernel) · [Uniform two-row gcd bound](50-squareclasses-and-common-divisors.md#the-common-divisor-of-two-rows)

## The residual cofactor at exponent 483

At $j=1$, the published bounded factorization gives $F_1=2\cdot5^2\cdot6\,358\,997\cdot Q$, where every prime factor of $Q$ exceeds $10^9$. Here $Q\equiv3\bmod5$ and $Q\equiv5\bmod8$. Thus an odd number of primes $q>10^9$, $q\equiv13,17\bmod20$, occur to odd valuation in $Q$. They all survive division by the square of a candidate prime. The witness $5\bmod8$ that follows from the second congruence can be the same prime. If $Q$ has a single odd-valuation prime, it must be $53$ or $77\bmod120$, since also $Q\equiv2\bmod3$. In fact $Q\equiv53\pmod{600}$. If $p^2\mid Q$ is a size-qualified square, then $Q/p^2\equiv53$ or $77\pmod{120}$ for every such $p$. Modulo 25, the residue $3/p^2$ is a fifth power only for $p\equiv 2,11,14,23\pmod{25}$. For every other prime class, $Q/p^2$ contains a prime $q>10^9$ of non-fifth-power residue with $5\nmid v_q(Q/p^2)$. This leaves the existence of the size-qualified square divisor at 483 open. [Published factorization and gap](64-the-second-period-nine-trace.md#what-is-known-about-the-unrestricted-integer-at-483)

The four exceptional classes persist at every higher 5-adic precision for the fifth-power test. Indeed $(\mathbf Z_5^\times)^5=\mu_4(1+25\mathbf Z_5)$ by cyclicity of the unit groups modulo $5^n$. Asking for a *25th* power instead leaves just $2,11,114,123\bmod125$.

There is also a limit to what combining finite character tests can prove here. Fix any modulus $M$ coprime to $Q$, replacing it by $\operatorname{lcm}(M,100)$. For any unit $w\equiv1\pmod4$, Dirichlet's theorem supplies distinct arbitrarily large primes $P\equiv Q^3w^5$ and $r\equiv Q^{-1}w^{-2}\pmod M$. They both split in $\mathbf Q(i)$ and $P^2 r^5\equiv Q\pmod M$. As $w$ varies, $P$ fills every allowed lift of the four exceptional classes at the 5-primary part of $M$. Indeed $Q/P^2$ is a fifth power precisely when $P$ lies in $Q^3$ times the fifth-power subgroup, since the quotient has exponent five. The Chinese remainder theorem permits $w\equiv1\pmod4$ independently. Thus all those finite residue measurements can agree with a cofactor which is itself a prime fifth power. Excluding a square divisor of the actual integer requires information beyond those measurements. For each of those four classes the verifier constructs a 681-digit prime $P$ inside the unrestricted prime-square window and a prime $r>10^9$ with $P^2r^5\equiv Q\pmod{1{,}131{,}000}$ and $0<P^2r^5-Q<10^{-325}Q$. Here $P\equiv1$ and $r\equiv5\pmod8$. Each $P=1+2^{1152}k$ has odd $0<k<2^{1152}$ and a certificate $c^{(P-1)/2}\equiv-1\pmod P$. Consequently the order of $c$ at any prime divisor of $P$ is a multiple of $2^{1152}$. Every such divisor exceeds $\sqrt P$, proving primality. The strict positive difference is checked as an integer. The [kernel bound for the actual cofactor](70-the-exact-squarefree-kernel-at-483.md) subsequently excludes these primes in the exact fifth-power case. [Finite controls](../scripts/benchmark_exterior_units.py)

Lean proves divisibility by 5, the exact 5-adic difference formula, the arithmetic preservation of the first differing digit, the square test modulo 5, the rank implication for column spans over a field, and the index congruence from a group element of prescribed order. The distribution and counting arguments above are written proofs. [Lean certificates](../lean/PrimeExteriorUnits.lean) · [Finite arithmetic controls](../scripts/benchmark_exterior_units.py)
