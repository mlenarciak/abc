# Which primes can divide the square factor?

Write $r^4+s^4=2d h^2$ for a primitive admissible pair, with $d>1$ squarefree. The following restrictions act on the primes of $h$ itself.

* If $d=1201$, then $89\nmid h$ at every height. At $d=3001$, the pair $(83,17)$ has $h=89$.
* If $d=1513=17\cdot89$, then $41\cdot113\nmid h$ at every height. **Each prime occurs separately on this very kernel.** The pair $(3823,475)$ has $h=265721$, a multiple of 41. The pair $(84549395,863521)$ has $h=129953071633009$, a multiple of 113.

These are unconditional consequences of factorization in quadratic rings. Lean checks the finite residue contradictions and the exact individual occurrences. [Lean certificates](../lean/MovingSquarePrimes.lean) · [Prime and orientation replay](../scripts/moving_square_primes.gp)

## Local equations at a prime of even norm valuation

Use the two factorizations of $\alpha_1=(r^2+i s^2)/(1+i)$ and $\alpha_2=rs+(r^2-s^2)\sqrt{-2}/2$. Write $\alpha_m=u_m\delta_m\gamma_m^2$. The units $u_m$ are squares modulo primes $q\equiv1\bmod8$. Each $\delta_m$ is the product of the selected factors above the primes of $d$, of norm $d$. [Factorizations and conditions on the selected branches](21-moving-kernel-descent.md)

Suppose $q\mid h$ and $q\nmid d$. For $t=r/s\bmod q$, one has $t^4=-1$. The branch of $i$ at which $\alpha_1$ vanishes and the branch of $\sqrt{-2}$ at which $\alpha_2$ vanishes are respectively

$$
j=-t^2,\qquad w=-2t/(t^2-1).
$$

Reducing the *conjugate* identities at these branches gives two square conditions in $\mathbf F_q$:

$$
 (1+j)\,\bar\delta_1(j)\ \text{is a nonzero square},\qquad
 t\,\bar\delta_2(w)\ \text{is a nonzero square}. \tag{1}
$$

Indeed the conjugates reduce to $(1-j)s^2$ and $2rs$, respectively. The factors $1+j$ and $1-j$ have the same quadratic character, and 2 is a square. The conditions apply at every positive $v_q(h)$, including repeated prime powers in $h$. For $q\mid d$, the factor over $q$ in $\delta_m$ requires the separate self-term calculation in the preceding note.

As $t$ runs over the four primitive eighth roots, $(j,w)$ runs over all four pairs of local branches. Negating $t$ fixes $j$ and reverses $w$. Replacing $t$ by its inverse reverses both. All four $t$ have the same quadratic character. Changing one of the two branches changes the corresponding character of $\bar\delta_m$ by $(d/q)$. The number of passing slopes is as follows.

| Character of $d$ at $q$ | Slopes $r/s\bmod q$ passing (1) for fixed $\delta_1,\delta_2$ |
|---|---|
| $(d/q)=-1$ | Exactly one of the four slopes |
| $(d/q)=+1$ | All four if both signs are positive, otherwise none |

These are counts of candidates for the necessary conditions. Every primitive eighth root lifts uniquely to each power of $q$, so the root counts also apply to labels modulo $q^{2v_q(h)}$.

For $d=1201=25^2+24^2$, at $q=89$ the values $(1+j)(25\pm24j)$ are nonsquares at both square roots of $-1$. Thus the Gaussian test alone excludes 89 regardless of the core choice. For $d=17\cdot89$ take Gaussian factors $1+4i,5+8i$ and use the roots $j=9\bmod41$, $j=15\bmod113$. At 41, $(1+j)(1\pm4j)(5\pm8j)$ has positive character when the two signs agree. At 113 it has positive character when they differ. Reversing $j$ at either prime leaves the character unchanged, because $d$ is a square at both. A single pair must make the same choices at the two core primes for all the prime divisors of $h$. This proves the joint exclusion.

The same calculation excludes $41\cdot113$ from the **entire product** $rs(r-s)(r+s)h$ on this kernel. At each of the two primes $q$, both $j$ and $1+j$ are squares. If $q\mid rs$, the nonzero reduction of $(r^2+js^2)/(1+j)$ is a square. If $q\mid r^2-s^2$, the reduction is $s^2$. Both cases force $\delta_1(j)$ to be a square. At $q\mid h$, (1) imposes the same condition because $\delta_1(j)\bar\delta_1(j)=d$ is a square modulo $q$. The incompatible signs at 41 and 113 apply however the two primes are allocated among the factors.

The pairs $(131704675765,44167239503)$ and $(23662116049,10666662685)$ each have $D=3026$. At the first, $41$ divides the numerator exactly once. At the second, $113$ divides the denominator exactly once. Taking the respective 41st and 113th multiples makes the individual linear valuations exactly two by the local lifting law. Thus each prime also occurs separately in the repeated part of a linear factor. [Individual examples and parity checks](../scripts/moving_square_primes.gp) · [Local lifting law](23-first-primes-on-odd-multiples.md)

More generally, let $A e^{(m)}=B^{(m)}$ be the two systems from the core. For every $q\mid h$ with $q\nmid d$ and $(d/q)=+1$, form $\ell_q=([p_i]_q)_i$, where brackets denote additive Legendre bits. Equation (1) adds one row $\ell_q\cdot e^{(m)}=b_q^{(m)}$ to each system. Here $b_q^{(m)}$ is the bit of (1)'s expression using the reference orientations at all core primes. Flipping the factor above $p_i$ changes it by precisely $[p_i]_q$. The row is independent of the chosen local branch. Different primes $q$ therefore impose simultaneous conditions on the same core unknowns.

## How many primes pass for a fixed choice at the core?

For each fixed pair of core factorizations, the relative natural density among primes $q\equiv1\bmod8$ with at least one passing label is $5/8$. The mean number of passing labels over all primes in this congruence class is exactly one. To compute it, work over $K=\mathbf Q(\zeta_8)$ and take square roots of

$$ d,\qquad (1+i)\bar\delta_1,\qquad \zeta_8\bar\delta_2.$$

These squareclasses are independent. At any $p\mid d$ their parity vectors at the four primes over $p$ are, up to permutations or complementation of the last two, $1111,1100,1010$. The extension is Galois over $\mathbf Q$. Conjugating $\delta_m$ exchanges it with $d/\delta_m$, and each conjugate of $1+i$ or $\zeta_8$ differs from it by a square in $K$. At a chosen place over split $q$, the three independent character bits are accordingly uniform on group elements. The second and third bits can be evaluated at the same place because the residue of $\zeta_8$ has the character of any primitive eighth root, while the reference signs of $j,w$ can be chosen independently. The number of passing labels is conjugacy-invariant, so Chebotarev counts it over rational primes. When the first bit is one, exactly one label passes. When it is zero, both remaining bits vanish with probability $1/4$ and then four labels pass. This gives a passing density of $1/2+1/8=5/8$ and a mean of $1/2+4/8=1$. [Chebotarev theorem, §3.2](https://www.college-de-france.fr/media/jean-pierre-serre/UPL9140953003901187132_14___Lectures_on_N_X.pdf#page=26)

Thus the set of allowable new primes has density $5/32$ among all primes. For a fixed $d$ and branch choices the integers up to $Y$ supported on these primes have count asymptotic to $cY(\log Y)^{-27/32}$ with $c>0$. This follows by applying the Frobenian multiplicative-function estimate to their indicator, taking it to be one at every positive power of an allowed prime. Including the finitely many primes of $d$ changes the constant. Taking the finite union over core choices gives the same order as an **upper bound** on the possible values of $h$ for fixed $d$. The constant depends on $d$, and even a single allowed prime can have large multiplicity. [Loughran–Matthiesen, Lemma 2.8](https://ems.press/content/serial-article-files/48228?nt=1#page=12)

## Finiteness with moving squares in the linear factors

Put $A_0=rs(r-s)(r+s)/4$, $M=\operatorname{sf}(A_0)$ and

$$B=\prod_{p^e\parallel A_0}p^{\lfloor(e-1)/2\rfloor}.$$

The four normalized marks are pairwise coprime. Checking each valuation, one obtains $J^2B^2=A_0 M$ and consequently

$$ W=\frac{\sqrt{A_0 M(r^4+s^4)}}{Bh}.$$

**Pointwise theorem.** On the rows of any fixed $M$, for any fixed finite set $S$ of primes,

$$
 W[Bh]_{\bar S}=r^{4+o_{M,S}(1)} \quad (r\longrightarrow\infty).
$$

In particular there are finitely many exceptions at each positive exponent loss in a subfamily where $[Bh]_{\bar S}=r^{o(1)}$. If the normalized linear marks are cube-free, then $B=1$ and it suffices to have $h$ supported on $S$. Arbitrarily large primes occurring exactly twice in those marks are allowed, and all multiplicities in $h$ at $S$ are allowed. The quartic kernel $d$ can vary.

Indeed $t=r/s$ gives a point of the fixed elliptic curve $Mv^2=t(t^2-1)$, with $v=2\sqrt{A_0/M}/s^2$. The even function $t$ has logarithmic height $\log r$. Siegel's fixed-place approximation theorem gives proximity $o(\log r)$ to any fixed point as the rational points go to infinity. Apply it over a fixed extension containing the preimages of $0,\infty,\pm1$ and of the four roots of $t^4+1$. At the real place it gives $s,r-s=r^{1+o(1)}$. At each $p\in S$, the sum of the local proximities to these divisors, with their multiplicities, gives the valuations of the primitive homogeneous forms up to a bounded constant. Hence $A_0=r^{4+o(1)}$ and $[A_0(r^4+s^4)]_S=r^{o(1)}$. In particular $[Bh]_S=r^{o(1)}$. Substitution proves the assertion. [Silverman, *The Arithmetic of Elliptic Curves*, Theorem IX.3.1](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=290)

There is a complementary conclusion on any fixed represented quartic kernel $D=2d$. Apply the same local approximation on $E_D:y^2=x^3+D^2x$ to its even function $x/D=(r/s)^2$. Pulling back the fixed marks $0,1,\infty$ gives $s,r-s=r^{1+o(1)}$ and $[A_0]_S=r^{o(1)}$. At odd primes use $r^2-s^2=(r-s)(r+s)$, and absorb the fixed factor four at 2. Thus $W[A_0/J]_{\bar S}=r^{4+o_{D,S}(1)}$. Any unbounded sequence of exceptions at fixed $D$ and loss $\varepsilon$ must carry at least $r^{\varepsilon-o(1)}$ in repeated **linear** factors outside every fixed $S$. Meanwhile $h\asymp_D r^2$ on the entire kernel. [Elliptic parametrization and infinite families](20-counting-moving-primes.md)

The primes occurring just once in $A_0$ all divide $M$. They can stay bounded even along an infinite balanced family. For $M=21$ the pair $(7,1)$ maps to $P=(147,1764)$ on $y^2=x^3-21^2x$. Its double has abscissa $625/16$, so Nagell–Lutz gives infinite order. In the compact product of the real, 2-adic and 3-adic point groups, some positive multiples of $P$ approach the identity. Translating by $P$ gives infinitely many primitive ratios $6<r/s<8$ that are units at 2 and 3. Throughout this family the product of the primes occurring exactly once in $A_0$ divides 21. Controlling the remaining factors $B$ and $h$ on unrestricted rows is the open height problem. [Numerical seed and valuation identities](../scripts/moving_square_primes.gp) · [Signed integer abc criterion](15-integer-abc-and-finite-exceptions.md)
