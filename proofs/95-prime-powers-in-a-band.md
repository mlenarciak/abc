# Prime powers shared by sparse sets of exponential values

## A bound independent of the starting point

For a nonempty finite set $I$ of nonnegative integers write
$$
 t=|I|,\quad H=\max I-\min I,\quad
 F_b=1+169\cdot29^{2b},\quad
 \Delta_I=\frac{\prod_{b\in I}F_b}{\operatorname{lcm}_{b\in I} F_b}.
$$
[Note 50](50-squareclasses-and-common-divisors.md) controls pairwise gcds. Here entire families can be treated even when the number of exponents grows. The two independent bases $13$ and $29$ enter differently. Only one exponent varies, but every common prime power gives a short relation involving both bases.

**Theorem 1.** Put $J(H)=\sum_{j=1}^{\lfloor\sqrt H\rfloor}j^2\lfloor H/j^2\rfloor$. Then
$$
          \Delta_I\le 377^{6J(H)}\le377^{6H\lfloor\sqrt H\rfloor}.
$$
The quotient obtained by replacing each $F_b$ by any positive divisor $A_b$ of it divides $\Delta_I$.

**Proof.** For each prime power $q^k$ incident to at least one exponent write $n_{qk}=\#\{b\in I:q^k\mid F_b\}$. Then
$$
              \Delta_I=\prod_{q^k:\,n_{qk}>0}q^{n_{qk}-1}.
$$
This follows by summing the valuations one level at a time. It also proves the divisibility assertion. Put $d=\operatorname{ord}_{q^k}(29^2)$, which exists since $q\ne13,29$. All incident exponents lie in one class modulo $d$, so $n_{qk}-1\le\lfloor H/d\rfloor$.

Fix an incident $b$. For any $s\equiv br\bmod d$, the relation $(-169)29^{2b}\equiv1\bmod q^k$ implies $q^k\mid N(r,s)$, where
$$
 N(r,s)=(-1)^r13^{2r_+}29^{2s_+}-13^{2r_-}29^{2s_-},
 \qquad a_\pm=\max(\pm a,0).
$$
Two integer pairs in $[0,\lfloor\sqrt d\rfloor]^2$ coincide in their residue $s-br\bmod d$. Take their difference and choose its sign so $r>0$ or $r=0,\ s>0$. Then $j=\max(|r|,|s|)$ satisfies $1\le j\le\sqrt d$. The numerator is nonzero by the valuations at 13 and 29.

Assign each level with $n_{qk}\ge2$ to one such pair. The product of $q$, one copy for every level assigned to a fixed pair, divides $|N(r,s)|$. Indeed, the largest assigned exponent of a given prime is at least the number of its assigned levels. Each of these copies needs to be counted at most $\lfloor H/j^2\rfloor$ times.

It remains to bound the product of the absolute numerators on the shell of index $j$. For $r,s\ge1$ set $A=13^{2r}$ and $B'=29^{2s}$. Pair the two signs of $s$. We have
$$
 |N(r,s)|\le 2AB',\qquad |N(r,-s)|\le A+B'\le AB'/4 .
$$
Thus one sign pair saves a factor two against $(AB')^2$. This absorbs the extra factor two in the bound $2\cdot13^{2j}29^{2j}$ for the two axes. On the shell, taking one of each pair of opposite vectors, the sums of $|r|$ and of $|s|$ both equal $3j^2$. For instance the side $r=j$ contributes $j(2j+1)$, and $1\le r<j$ contributes $2\sum_{r<j}r$. The shell product is therefore at most $377^{6j^2}$. Multiplication over the shells proves the stated bound.

## Sparse sets and independent squareclasses

**Lemma 2.** If $g$ is coprime to $377$ and the image of
$(r,s)\mapsto13^r29^s\bmod g$ has order $N$, then $\log g=o(\sqrt N)$ as $N\to\infty$, uniformly in $g$. Also $\log g=O(\sqrt N)$ effectively for all $N$.

**Proof.** The relation lattice has index $N$. A shortest nonzero vector has length $\lambda\le\sqrt{2N}$ by the square pigeonhole argument. Its nonzero numerator gives $\log g\ll\lambda$. If $\log g\ge\eta\sqrt N$ for some fixed $\eta>0$, then $\lambda\gg_\eta\sqrt N$. Extend a shortest vector to a basis. Subtracting a multiple of that vector makes the parallel component of the other at most $\lambda/2$, while its perpendicular component is $N/\lambda$. Thus both basis vectors have length $O_\eta(\sqrt N)$.

The corresponding two positive rational units $u_i=13^{r_i}29^{s_i}$ have logarithmic heights $O_\eta(\sqrt N)$, are multiplicatively independent, and are both one modulo $g$. By [Corvaja and Zannier, Proposition 2](https://arxiv.org/pdf/math/0311030#page=7), for every fixed $\delta>0$ and all but finitely many such independent pairs,
$$
 \log g\le\sum_{q\nmid377}\min\{v_q(u_1-1),v_q(u_2-1)\}\log q
                    \le \delta\max_i h(u_i).
$$
Here $q$ runs through rational primes. The valuations at 13 and 29 recover the basis vectors, so a finite list has bounded $N$. Taking $\delta$ sufficiently small proves the claim.

**Theorem 3.** Uniformly over all nonempty $I\subseteq[B,2B]$,
$$
 \log\Delta_I=o(tB),\qquad
 \sum_{b\in I}\log\gcd\bigl(F_b,\operatorname{lcm}_{c\in I\setminus\{b\}}F_c\bigr)=o(tB)
 \qquad(B\to\infty).
$$
The empty least common multiple is one.

**Proof.** For $g=\gcd(F_b,F_{b+h})$ we have $29^{2h}\equiv1$ and $13^4\equiv29^{-4b}\bmod g$. Thus $N\le8h$ in Lemma 2, giving $G(B):=\sup_{b\ge0,\,1\le h\le B}\log g=o(\sqrt B)$. Bounded $N$ contributes only $O(1)$. Each shared level occurs $n_{qk}\le2(n_{qk}-1)$ times in the sum in the theorem. That sum is at least $\log\Delta_I$, and divided by $t$ it is at most
$$
 \min\bigl\{(t-1)G(B),\,12(\log377)B^{3/2}/t\bigr\}
        \le\sqrt{12(\log377) B^{3/2}G(B)}=o(B).
$$
The first estimate in the minimum uses the sum over pairs. The second uses Theorem 1.

**Corollary 4.** Choose any divisors $A_b\mid F_b$ and any set $S$ of primes, which may depend on $I$. Let $D'_b$ be the product of primes outside $S$ at which $A_b$ has odd valuation. If $R\subset I$ indexes any basis of the vectors $(v_q(A_b)\bmod 2)_{q\notin S}$, then
$$
             \prod_{b\in I\setminus R}D'_b\ \bigm|\
             \frac{\prod_{b\in I}A_b}{\operatorname{lcm}_{b\in I}A_b}
                 \ \bigm|\ \Delta_I .
$$
In particular, for $I\subseteq[B,2B]$ and fixed $\eta>0$, if $\log D'_b\ge\eta B$ on $I$, the rank is $t-o(t)$. With the weaker hypothesis $\log A_b\ge\eta B$, one can still choose $t-o(t)$ multiplicatively independent $A_b$.

**Proof.** Any prime counted on the left occurs in a basis vector. Its valuation in the middle quotient is at least the number of incident rows minus one. This proves divisibility, and Theorem 3 gives the rank bound.

For the last assertion assign each prime dividing some $A_b$ to a row maximizing its valuation, breaking ties arbitrarily. Form real vectors $z_b=(v_q(A_b)\log q)_q$, and write $z_b=u_b+r_b$ according as the prime is assigned to $b$ or elsewhere. Then $\sum_b\|r_b\|_1\le\log\Delta_I$. Discard the $o(t)$ vectors with $2\|r_b\|_1\ge\eta B$. The others satisfy $\|u_b\|_1>\|r_b\|_1$, and the $u_b$ have disjoint support. A nontrivial linear combination has strictly positive norm by the triangle inequality. Taking valuations rules out any multiplicative relation.

## How much of a cofactor lies at moving primes?

Write $W=Bt$. Below, a loss $o(W)$ in total logarithmic size implies a loss $o(B)$ outside $o(t)$ rows by Markov's inequality, since the losses are nonnegative. Put
$$
 M_b(Y)=\sum_{q\le Y}v_q(F_b)\log q,\qquad
 L(Y)=\exp\left(-\frac{\log Y}{51.9\log\log Y}\right) \quad(Y\ge3).
$$

**Theorem 5.** Uniformly for $I\subseteq[B,2B]$, $t\ge1$, and $Y\ge3$,
$$
 \sum_{b\in I} M_b(Y)\le O(Y^2L(Y)\log B)+o(W).
$$
In particular the sum is $o(W)$ for
$$
         Y=Y_*=\sqrt W\exp\left(c\,\frac{\log W}{\log\log W}\right),
                     \qquad 0<c<1/207.6.
$$

**Proof.** For sufficiently large primes [Stewart, Lemma 5](https://arxiv.org/pdf/2206.01275#page=5) gives $v_q(F_b)<qL(q)\log b$, since the coefficient ratio $169$ and base ratio $841$ are multiplicatively independent. The finite set of remaining primes contributes $o(B)$ per row. Indeed for any fixed $q\nmid377$, apply the Subspace Theorem [as stated by Bilu, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5) to $(169\cdot29^{2b},1)$ with forms $X,Y$ at infinity, 13 and 29, and $X+Y,Y$ at $q$. The product is $q^{-v_q(F_b)}$. A fixed positive multiple of $B$ in the logarithmic valuation would force these points into finitely many proper linear subspaces, each containing at most one. The two excluded primes never divide $F_b$.

Keep the largest valuation at each prime. Their total logarithmic cost is $O(Y^2L(Y)\log B)+o(B)$ by eventual monotonicity of $qL(q)$ and $\sum_{q\le Y}\log q\ll Y$. The other levels cost at most $\log\Delta_I=o(W)$. Finally the coefficient of $\log W/\log\log W$ in $\log(Y_*^2L(Y_*)\log B/W)$ tends to $2c-1/103.8<0$.

Suppose now that $F_b=p_b^2m_b$ with $p_b$ prime and $p_b^4\ge29^{3b}$ on $I$. Then $p_b$ occurs exactly twice for large $B$. For any basis $R$ of the squareclasses of the $m_b$, write $m_b=D_b f_b^2$ with $D_b$ squarefree. Corollary 4 and Theorem 5 imply
$$
       2\sum_{b\notin R}\sum_{q>Y_*} v_q(f_b)\log q
                    \ge \sum_{b\notin R}\log m_b - o(W).
$$
Thus on all but $o(t)$ rows outside the basis, the cofactor is a square on primes above $Y_*$ up to a factor of logarithmic size $o(B)$. Even the retained squares can be taken pairwise coprime at a further total cost of $o(W)$, by the assignment in the proof of Corollary 4.

## Common Fermat depth and additional lifting

For odd $q\nmid377$ put $h_q(a)=v_q(a^{q-1}-1)$ for $a=13,29$, and $e_q=\min(h_q(13),h_q(29))$. Throughout this section sums omit $2,13,29$. At every incidence $q\mid F_b$ we have
$$
 k:=v_q(F_b)=v_q\big(13^{2(q-1)}29^{2b(q-1)}-1\big)\ge e_q.
$$
Indeed raising $-169\cdot29^{2b}$ to the power $q-1$ preserves the valuation of its difference from one. For $b\ge1$ strict inequality forces the two factors on the right to have equal depth, so
$$
                 h_q(29)=e_q,\qquad h_q(13)=e_q+v_q(b).
$$

**Proposition 6.** Using the estimate of [Jaswal, preprint of 5 December 2026, Theorem 1.4, (1.2)](https://manvirjaswal.github.io/papers/largest-prime-factor/jaswal-largest-prime-factor.pdf#page=4),
$$
                 \sum_{q\le Y}e_q\log q=o(Y^{7/6}).
$$
Consequently for any fixed $0<\epsilon<1/7$ and $Y_0=W^{6/7}$,
$$
 \sum_{b\in I}\sum_{q\le Y_0}
       \min\bigl(v_q(F_b),e_q+\lfloor W^{1/7-\epsilon}\rfloor\bigr)\log q
                    =o(W).
$$

**Proof.** Both bases modulo $q^{e_q}$ are roots of $X^{q-1}-1$, a group of order $q-1$ by simple root lifting. Lemma 2 therefore gives $e_q\log q=o(\sqrt q)$. The cited estimate applied to the independent rationals $13,29$ gives, for integer $S\ge1$,
$$
 \sum_{\substack{X<q\le2X\\e_q\ge S}}\log q
     \ll X S^{-2/3}(1+\log(2+S))^{1/3}.
$$
Sum over $S$ up to the largest depth $M=o(\sqrt X/\log X)$ in the interval. This gives
$$
  \sum_{X<q\le 2X} e_q\log q
     \ll X M^{1/3}(\log X)^{1/3}=o(X^{7/6}),
$$
so the first assertion follows by dyadic summation. In the second sum retain a largest truncated valuation at each prime. Their total cost is $o(Y_0^{7/6})+O(Y_0 W^{1/7-\epsilon})=o(W)$. The rest cost at most $\log\Delta_I$.

Thus a cofactor with $\log m_b\gg B$ supported on primes up to $Y_0$ must, outside $o(t)$ rows, carry nearly all its logarithmic size at primes with $k-e_q>W^{1/7-\epsilon}$. By Theorem 5 these can also be restricted to $q>Y_*$.

### Restriction by multiplicative order

Call a prime active when it divides some $F_b$. For $1\le D\le Y$ write $d_q=\operatorname{ord}_q(29^2)$. A refinement separates the primes of small order.

**Corollary 7.** For active primes of order $d_q\le D$ one has
$$
    \sum_{\substack{q\le Y\ \mathrm{active}\\d_q\le D}} e_q\log q
                   \ll \min\{D^{3/2},\,Y D^{1/6}\}.
$$
The first bound is elementary.

**Proof.** The order $d_q$ persists modulo $q^{e_q}$ by lifting roots of $X^{q-1}-1$. Each of the $e_q$ levels divides the numerator of a single signed relation on a shell of index $j\le\sqrt{d_q}$, as in Theorem 1. Charging these levels once bounds the sum by $6\log(377)\sum_{j\le\sqrt D}j^2$. Individually the same numerators give $e_q\log q\le 2\log(377)\sqrt{d_q}+\log 2$. On a dyadic interval $(X,2X]$ the depth cutoff is therefore $O(\sqrt{\min(D,2X)}/\log X)$. Summing the cited estimate of Jaswal with this cutoff gives $O(XD^{1/6})$, proving the other bound.

### The first representative remains uncontrolled

The distinction matters even at small primes. At $q=5$, $b=3$ one has $k=4$ and $e_q=1$. Whenever $q\mid F_b$ and $h_q(29)=e_q$, put $d=\operatorname{ord}_q(29^2)$. The element $29^{2d}$ has depth $e_q$ at one, so its powers generate the kernel of reduction modulo $q^{e_q}$ in the units modulo $q^{e_q+j}$. Hence $q^{e_q+j}\mid F_b$ selects one class of $b\bmod dq^j$ for each $j\ge0$. The estimates above do not exclude an unusually small first representative of that class for a moving $q$, including the original large prime $p_b$.

## Verification

The [Lean module](../lean/OverlapMass.lean) checks monotonicity of the overlap for divisors, the projection bound at one prime given coverage by the basis, the paired-numerator estimate, the numerical sum of shell weights and the interpolation of the two bounds. The arithmetic and asymptotic arguments connecting these lemmas are written proofs. Only Proposition 6, its applications and the second estimate of Corollary 7 invoke Jaswal's preprint.

The [band check](../scripts/band_mass.py) compares product/lcm against a reconstruction from pairwise gcds, checks the signed shell products through index 64 and tests projection on divisors. For $128\le b\le383$ the actual $\log\Delta$ is about $1404.556$ against an upper bound of about $119487.283$. It also checks the signed classes of $13\cdot29^b\pm i$ modulo the Gaussian prime generators over $2,5,13,29$ by independent quadratic characters. Both matrices of 512 classes and seven generators have rank 519, on $b=256,\ldots,511$ and on the first 256 progression exponents.

The [lifting check](../scripts/cofactor_lifting.py) tests the two depth bounds and four further lifts at each of the 645 active primes up to 20,000. These finite checks give no asymptotic or first-hit conclusion.
