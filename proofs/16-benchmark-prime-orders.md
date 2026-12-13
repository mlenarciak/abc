# Which primes occur in the benchmark squarefree cofactors?

Write $C=13\cdot29^{227}$, $a=29^{512}$ and $F_j=1+C^2a^j=2d_j Y_j^2$, where $j\ge0$ and $d_j$ is odd and squarefree. For a prime $p\nmid2\cdot13\cdot29$, call $p$ incident if it divides at least one $F_j$. Since $a$ is a unit, incidence is equivalent to
$$
-C^{-2}\in\langle a\rangle\quad\text{in }\mathbf F_p^\times .
$$
This distinguishes values along the progression from arbitrary roots of $C^2X^{512}+1$. A further test below determines exactly which incident primes occur in at least one $d_j$.

## The cubic test

If $p\equiv1\pmod3$ and 29 is a cube modulo $p$, incidence forces 13 to be a cube. Indeed, $13^2 29^{454+512j}=-1$ modulo $p$, and squaring is invertible in the quotient by cubes. At $p=157$, the polynomial $C^2X^{512}+1$ has root 35, but $29^{52}=1$ and $13^{52}=144\pmod {157}$. In fact $157$ divides no $1+13^2 29^{2n}$ for any $n\ge0$. [Lean witness for all exponents](../lean/OddPrimeSupport.lean)

The previous dyadic Frobenius test has density $10923/65536$. Imposing this additional cubic test leaves a fixed Frobenius set of density
$$
\gamma=\frac{10923}{65536}\frac{16}{18}=\frac{3641}{24576}.
$$
Every prime of every $d_j$ lies in this set, up to the finitely many ramified primes, which may be adjoined. This is the density of the **containing set**. [Dyadic field and count](13-prime-support.md) · [Exact finite group checks](../scripts/benchmark_orders.py)

**The Mordell cube subfamily.** The condition $x=29^{227+256j}=W^3$ is exactly $j\equiv1\pmod3$. Here the cubic restriction is stronger. At any incident prime, $13^2W^6=-1$ gives the explicit cube root $(-13W^2)^3=13$. In the cubic Galois group described below, all nine elements with nontrivial cyclotomic action pass, and among the remaining nine only the three fixing a cube root of 13 pass. This replaces $16/18$ by $12/18$ and gives the smaller containing density
$$
\gamma_{\rm cube}=\frac{10923}{65536}\cdot\frac23=\frac{3641}{32768}.
$$
The endpoint inequalities below therefore hold with $\gamma_{\rm cube}$ on the cube subfamily. For a strict comparison, $p=61$ divides $F_2$, but $13^{20}=47\pmod{61}$, so it divides no cube-subfamily term. The exact odd-valuation criterion later in this note uses the full progression. [Lean cube identity](../lean/OddPrimeSupport.lean) · [Cubic group and prime checks](../scripts/benchmark_orders.py)

## Independent odd-power tests

Fix an odd prime $\ell\notin\{13,29\}$ and $n=\ell^H$ with $H\ge1$. In $K=\mathbf Q(\zeta_n)$ the valuations over 13 and 29 show that their two classes generate $(\mathbf Z/n)^2$ modulo $n$th powers. Kummer theory gives the Galois group of $L=K(29^{1/n},13^{1/n})$ over $\mathbf Q$ as $(\mathbf Z/n)^2\rtimes(\mathbf Z/n)^\times$, with scalar action. The lifts fixing both radicals split the group since their $n^2$ monomials form a $K$-basis. [Kedlaya, §§1.2.6–1.2.9](https://kskedlaya.org/cft/sec_Kummer_theory.html)

Inertia at $\ell$ maps onto the entire cyclotomic unit group. Commuting an inertia lift of $-1$ with translations shows that the normal closure of inertia contains twice every translation, hence every translation. Its image in the unit group is already surjective. Thus every nontrivial Galois subfield of $L$ ramifies at $\ell$. The dyadic field and all the fields from other chosen index primes are unramified at $\ell$ by their defining polynomials. Intersecting with their compositum proves the required joint linear disjointness for each finite collection.

For $1\le r\le H$ test whether $p\equiv1\pmod{\ell^r}$ and 29 is an $\ell^r$th power. If both hold, incidence forces 13 to be one too. In group coordinates $(s,A,B)$, with $A$ the translation on the radical of 29, first failure at depth $r$ means $s\equiv1$, $A\equiv0\pmod{\ell^r}$ and $B$ divisible by $\ell^{r-1}$ but not $\ell^r$. Its fraction is
$$
\frac{1}{\varphi(\ell^r)}\frac{1}{\ell^r}\frac{\ell-1}{\ell^r}=\ell^{1-3r}.
$$
Chebotarev therefore multiplies the earlier density by $1-\sum_{r=1}^H\ell^{1-3r}$ for each selected prime. For $\ell=3,H=1$, two elements of the group of order 18 fail. The fixed-field Mertens theorem applied to this finite union of conjugacy classes, with the cutoff $y=\log(3d)$ as in the dyadic proof, gives
$$
\varphi(d)/d\gg(\log\log(3d))^{-\gamma}.
$$
The same inequality holds with $\gamma$ replaced by $c_*+\eta$ for every fixed $\eta>0$, with a constant depending on $\eta$, where
$$
c_*=\frac{10923}{65536}
\prod_{\substack{\ell\text{ odd prime}\\\ell\notin\{13,29\}}}
\left(1-\frac{\ell}{\ell^3-1}\right)>0 .
$$
Indeed, a finite selection of tests approximates this convergent positive product from above. For the stripped modular degree on exceptional indices this improves the necessary lower bound to $N^{11/4}/((\log N)^3(\log\log N)^\gamma)$ up to a constant. For the classical degree the power of $\log N$ is two. The power $11/4$ is the same in both tests. [Mertens for Chebotarev sets, Theorem A](https://arxiv.org/pdf/2103.14747#page=3) · [Degree endpoint calculation](13-prime-support.md)

## Which incident primes occur to odd valuation?

For an incident $p$, put $h=v_p(29^{p-1}-1)$ and $t=v_p(13^{p-1}-1)$. Then
$$
p\nmid d_j\text{ for every }j\ge0\quad\Longleftrightarrow\quad t<h\text{ and }t\text{ is even}.
$$
In particular, losing an incident prime at every index requires both $29^{p-1}\equiv1\pmod{p^3}$ and $13^{p-1}\equiv1\pmod{p^2}$.

To see this, write $m=\operatorname{ord}_p(a)$ and let $j_0$ be the first hit. All hits are $j_0+mk$. Put $g=a^m$, $u=-C^2a^{j_0}$ and $s=v_p(1-u)$. Both $g$ and $u$ equal 1 modulo $p$. For odd $p$ and $v_p(z-1)>0$, binomial expansion gives $v_p(z^k-1)=v_p(z-1)+v_p(k)$ for $k>0$, by first treating a unit exponent and then successive powers of $p$. Applying this to powers of $29^{\operatorname{ord}_p(29)}$ gives $v_p(g-1)=h$. Also
$$
u^{p-1}=(13^{p-1})^2(29^{p-1})^{454+512j_0}.
$$
The second factor is 1 modulo $p^h$, and the first differs from 1 to order $t$. Raising $u$ to the exponent $p-1$ preserves $s$, so $s=t$ if $t<h$ and $s\ge h$ if $t\ge h$.

When $s<h$, each $1-ug^k$ has valuation $s$. When $s\ge h$, $g$ generates all units congruent to 1 modulo $p^h$ in $(\mathbf Z/p^r)^\times$ for $r\ge h$, since its order is $p^{r-h}$. Exactly one class of $k$ modulo $p^{r-h}$ gives valuation at least $r$. Thus every $r\ge h$ occurs with frequency $(p-1)/p^{r+1-h}$ among the hits, proving the assertion. This describes the union over indices. [Note 00](00-effective-abc.md) gives a uniform height bound on each exceptional index.

An exhaustive computation through $10^6$ found 10,571 incident primes among 78,495 eligible primes. All have $h=1$. Three separate examples at $p=5$ exercise constant odd, constant even, and variable valuations. [Reproducible checks](../scripts/benchmark_orders.py) · [Arithmetic output](../ARITHMETIC.txt)
