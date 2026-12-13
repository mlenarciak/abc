# Odd-valuation primes at all odd Pell indices

For a positive integer $U$, put $N=U^2+1$ and write
$$
 (U+\sqrt N)^n=U_n+S_n\sqrt N,\qquad
 C_n(U)=\prod_{\substack{q\ {\rm prime},\ q\nmid N\\ v_q(S_n)\ {\rm odd}}}q,\qquad
 L(n)=\prod_{\ell^a\parallel n}\ell^{a(a+1)}.
$$
Write $S_r(V)$ when the initial parameter is $V$ and simply $S_r$ when it is $U$.

**Theorem.** For odd $n>0$ one has
$$
                  C_n(U)\ \ge\ L(n)\ \ge\ n^2
$$
with exactly two types of exceptions.

* If $n=3$ and $4U^2+1=5z^2$ for an integer $z$, then $C_3(U)=5$. This includes $U=1,19$.
* If $U=1$ and $n=7$, then $S_7=13^2$ and $C_7(1)=1$.

Both exceptions disappear for $5\mid N$. In particular the full inequality holds at **every** $U=13\cdot29^b$, $b\ge0$. This gives a quantitative result about odd valuations in the auxiliary sequence. These valuations occur doubled in $U_n^2+1=NS_n^2$, so the theorem does not force any new prime in $N$.

The proof below uses a published theorem about a quartic equation. For $5\mid N$, the Lean proof takes only its indicated special case as an input. Section 5 gives an independent Lean result using local tests alone.

## 1. Ordering the prime powers

For odd $h$ the norm and composition formulas give
$$
              U_h^2+1=NS_h^2,\qquad S_{hk}=S_h S_k(U_h).
$$
Every prime divisor of an odd-index $S_h$ is odd and $1\bmod4$, since its residue field contains a square root of $-1$. At an odd prime $q\mid N$ one has $S_h\equiv hU^{h-1}\bmod q$. At a prime $q\mid S_h$ outside $N$, let $t_q$ denote the order of
$$
 \rho=(U+Y)/(U-Y)\quad\text{in}\quad
 \mathbf F_q[Y]/(Y^2-N).
$$
The denominator and $2Y$ are units. Thus $t_q\mid j$ exactly when $q\mid S_j$, so $t_q>1$ and $t_q\mid h$. Frobenius fixes $\rho$ or takes it to its inverse, giving
$$
              t_q\mid q-(N/q),\qquad q\ge2t_q-1 .                  \tag{1}
$$
The factor two uses oddness of $t_q$. See [Note 83](83-integral-simplest-quartics.md) for the order calculation.

If $k$ is coprime to $S_h$, then every prime $q\mid S_h$ satisfies $S_k(U_h)\equiv k U_h^{k-1}\not\equiv0\bmod q$. The two factors of $S_{hk}$ are coprime, and therefore
$$
                     C_{hk}(U)=C_h(U)C_k(U_h).                    \tag{2}
$$

Now append the prime powers of $n$ in **decreasing order of their base primes**. Before appending $\ell^a$, every prime factor of the index $h$ already formed exceeds $\ell$. Each prime of $S_h$ dividing $N$ then exceeds $\ell$ because it divides $h$. Each remaining one exceeds $\ell$ by (1). Thus (2) applies at every step. A prime $3\bmod4$ can also be appended at any time.

## 2. A single prime power

Consider $P=\ell^i$ with $i\ge1$ and $\ell$ an odd prime. Put
$$
 k=P/\ell,\quad V=U_k,\quad M=V^2+1=NS_k^2,\quad H=S_P/S_k=S_\ell(V).
$$
Let $B=H/\ell$ if $\ell\mid N$, and $B=H$ otherwise. Write $R_P$ for the squarefree part of $B$.

For $\ell\mid N$, [Note 84](84-pell-prime-power-layers.md) already proves $R_P\ge P^2$. For $\ell\nmid N$, the prime $\ell$ cannot divide $S_P$, as its rank would be a nontrivial power of $\ell$ dividing $\ell\pm1$. In particular $\ell\nmid M$. Since $H\equiv\ell V^{\ell-1}\bmod M$, the integer $B$ is coprime to $M\ell$ in this case as well. Every prime $q\mid B$ has rank exactly $P$, since it divides $S_P$ and avoids $S_k$. The prime sets for different powers are disjoint, and
$$
                   C_{\ell^a}(U)=\prod_{i=1}^{a}R_{\ell^i}.        \tag{3}
$$

For $\ell\nmid N$ and $V>1$, a square $H=z^2$ would give distinct positive solutions $(V,1)$ and $(U_P,z)$ of
$$
                     X^2+1=(V^2+1)Z^4.
$$
Indeed $S_\ell(V)>1$ by its recurrence. This contradicts [Chen and Voutier, Theorem D](https://arxiv.org/pdf/1401.5450#page=3), with the coefficient $V^2+1\ge3$ kept intact. If $V=1$ then $U=k=1$. The positive solutions at coefficient 2 are $(1,1)$ and $(239,13)$ by [Ljunggren's theorem as recorded by Chen and Voutier](https://arxiv.org/pdf/1401.5450#page=2). As $(1+\sqrt2)^7=239+169\sqrt2$ and $U_j$ increases strictly at positive odd indices, $B$ is then square only at $P=7$.

If $R_P$ contains at least two primes then (1) gives $R_P\ge(2P-1)^2>(9/5)P^2$. We treat one prime next.

## 3. Two families of projective lines

Suppose $\ell\nmid N$ and $H=q z^2$ with $q$ prime. Let $\chi$ be the Legendre symbol at $q$, extended by zero. For positive odd $r$ prime to $\ell$, the Jacobi identity in Note 83 gives
$$
        1=(S_r/S_P)=(S_r/S_k)(S_r/q)(S_r/z)^2,\qquad
        \chi(S_r)=1.
$$
For each $r$ coprime to $\ell$, the indices $4r+P$ and $8r+P$ are odd and coprime to $\ell$. Reduction modulo $q$ gives
$$
 S_{4r+P}=U_P S_{4r},\qquad S_{8r+P}=2U_{4r}S_{4r+P}.
$$
Hence $\chi(2U_{4r})=1$, and $\chi(S_{4r})=\chi(U_P)$ is independent of $r$. The first identity of signs extends to every $P\nmid r$. Indeed take $e=\gcd(P,r)$ and restart at $U_e$ with indices $P/e,k/e,r/e$. The quotient $H$ is unchanged, and the first coordinate at the new index $4r/e$ is still $U_{4r}$.

Use the character matrix of [Note 84](84-pell-prime-power-layers.md) for the form $\operatorname{Tr}(x\bar y)=2(x_1y_1-Nx_2y_2)$. It is nondegenerate since $q\nmid 2N$. Each choice of one representative per projective line gives $A^{\mathsf T}A=qI$ by exactly the same change of variables. In the quadratic algebra of (1) put $\omega=(U+Y)^4=\rho^2$, of order $P$ and norm one. The $2P$ elements
$$
                   \omega^j,\quad Y\omega^j\qquad(0\le j<P)
$$
give distinct lines. Two proportional norm-one elements differ by a sign and $P$ is odd. The projective class of $Y$ has order two, so the two families are disjoint.

Give the first $P$ columns weight one and all other columns weight zero. Each row $\omega^i$ returns $P-1+\chi(2)$, from the signs of $2U_{4(i-j)}$ with differences taken modulo $P$. On a row $Y\omega^i$ the entries are the signs of $2N S_{4(i-j)}$. Exactly one vanishes, and at least $P-P/\ell$ agree. The absolute row sum is at least $P-2P/\ell+1$. Comparing the squared norms and dividing by $P$ gives
$$
          q\ge (P-1+\chi(2))^2+(P-2P/\ell+1)^2 .                   \tag{4}
$$
This works for both split and nonsplit quadratic algebras.

For $\ell\ge5$ the second square is at least $(3P/5+1)^2\ge4P-4$, so $q\ge P^2$. For $\ell=3$ a positive diagonal gives the same conclusion immediately. With a negative diagonal $q\equiv5\bmod8$. For $P\ge81$, (4) suffices. For $P=27$ it gives $q\ge725$, and none of $725,\ldots,728$ is $\pm1\bmod27$. For $P=9$ it gives $q\ge65$ and there is no number in $[65,81)$ both $5\bmod8$ and $\pm1\bmod9$. For $P=3$ the only possible $q<9$ is 5.

## 4. Paying for the two small exceptions

We need a little more than $P^2$ at some first powers. For odd $\ell$ and any $V$, the recurrence at odd indices gives
$$
          S_\ell(V)\equiv1+V^2(\ell^2-1)/2\pmod8.                 \tag{5}
$$
Indeed $S_{r+4}=(4V^2+2)S_{r+2}-S_r$ and the formula at $r=1,3$ starts the induction.

Suppose $P=\ell\equiv\pm1\bmod8$. Except at $(U,\ell)=(1,7)$, we claim $R_\ell\ge (9/5)\ell^2$. Two prime factors suffice by (1). For a single prime $q$ and $\ell\nmid N$, (5) gives $q\equiv1\bmod8$. Thus (4) gives $q\ge\ell^2+(\ell-1)^2$, which suffices for $\ell\ge17$. At $\ell=7$ it gives $q\ge85$, hence $q\ge89$ by the same congruence.

If $\ell\mid N$ then $\ell\equiv1\bmod8$, so (5) again gives $q\equiv1\bmod8$ after division by $\ell$. By Note 84 the order-$P$ subgroup $G$ in $\mathbf F_q^\times$ satisfies $\chi(1+y)=1$ off the identity, and $\chi(2)=1$. All sums of two elements of $G$ are therefore nonzero squares. The subgroup case of [Hanson and Petridis, Theorem 1.2](https://arxiv.org/pdf/1905.09134#page=3) gives $q\ge2P^2+1$.

Here is a short argument for that case, also valid at any higher power with coincident diagonal and off-diagonal signs $s$. Put $d=(q-1)/2$ and
$$
           f(X)=\sum_{y\in G} y(X+y)^{d+P-1}-sP .
$$
Power sums over $G$ vanish in degrees $1,\ldots,P-1$ and equal $P$ in degree $P$. Thus the leading coefficient is $P\binom{d+P-1}{P-1}$ in degree $d$ and is nonzero since $P\le d$. At each $x\in G$ use $(x+y)^d=s$ and the same power sums on the Taylor coefficients of orders $0,\ldots,P-1$. The constant term cancels $sP$, and every other term vanishes. Hence $d\ge P^2$.

Two exceptional *first* powers need separate checks at their second powers.

* For $U=1$, $S_{49}=13^2\cdot293\cdot40710764977973$. Both factors after $13^2$ are primes, as verified in the accompanying PARI script. Neither divides $N=2$. Thus $C_{49}(1)>(9/5)7^6$.
* Suppose $4U^2+1=5z^2$. Reduction modulo 8 and 3 gives $U$ odd and $3\nmid U$. At $P=9$ the quotient $H=4U_3^2+1$ is $-1\bmod3$. If $R_9=q$ is prime then $q\equiv-1\bmod9$ by (1) and $q\equiv5\bmod8$ by (5). Thus $q\equiv53\bmod72$. The first candidate at least 81 is 125, which is composite. Hence $q\ge197>(9/5)\cdot81$. The case of two primes already has this gain. In particular $R_3R_9\ge3^6$.

By (3) the asserted bound now holds at every prime power except the two stated first powers. For $\ell\equiv\pm1\bmod8$ the factor $9/5$ persists through all higher powers.

Return to the descending order of Section 1. Every block after the first starts with a parameter $U_h>1$. If $U=1$ and the first block would be $7^1$, move it to the end whenever there is another block. This is allowed since $7\equiv3\bmod4$, and avoids the exception at seven.

A loss at a block $3^1$ means $4U_h^2+1=5z^2$ with $3\nmid h$. We show that every prime of $h$ must be $\pm1\bmod8$. First $3\nmid U$, since $3\mid U$ would imply $3\mid U_h$. Also $5\mid S_{3h}$ and $5\nmid NS_h$ by $4U_h^2+1\equiv-3\bmod NS_h^2$. By (1), the rank of 5 is 3. For each divisor $e$ of $h$, $e\equiv\pm1\bmod6$ and $S_e\equiv\pm1\bmod5$, since $\varepsilon^6\equiv-1$ in the quadratic algebra modulo 5. We have
$$
 1=(5/S_e)=\bigl((4U_h^2+1)/S_e\bigr)=(3/S_e)=(S_e/3)=(2/e).
$$
Here $S_e\mid S_h$ and $S_e\equiv1\bmod4$. The last step follows from the periodic values $1,-1,-1,1$ of $S_1,S_3,S_5,S_7$ modulo 3, since $4U^2+2\equiv0\bmod3$. Taking $e$ prime proves the claim.

Thus if $h>1$ a preceding block has a factor at least $9/5$ beyond its required bound. This compensates the loss of $5/9$ at three. For $h=1$ the only possibilities are $n=3$ itself and the reordered $U=1,n=21$. In the latter the final block at seven has initial parameter $U_3=7$ and supplies the same gain. Finally $C_1(U)=L(1)=1$.

## 5. Which cases need only local tests?

For $5\mid N$ let $d\mid n$ be any divisor whose primes $\ell$ each meet at least one of the following conditions.

1. $\ell\mid N$.
2. $U$ is odd and $\ell\equiv3,5\bmod8$.
3. For some positive odd $g$ supported on the primes of $N$, the Jacobi symbol $(\ell/g)$ is $-1$.

Then **$C_n(U)\ge L(d)$ without any quartic-equation input**. Each condition persists when passing from $U$ to $U_h$ at an odd index, because $U_h\equiv U\bmod2$ and $N\mid U_h^2+1$. The first case follows from Note 84. In the second case (5) gives $S_\ell(U_h)\equiv5\bmod8$, excluding a square. In the third case the Jacobi calculation of Note 83 gives $(S_\ell(U_h)/g)=(\ell/g)=-1$. This suffices at every step because $5\mid N$ excludes the only possible loss at $P=3$ and the nonsquare tests exclude the loss at seven.

Write $n=hd$. Even without the coprimality in (2), every prime counted by $C_d(U_h)$ avoids $NS_h$ by definition. Thus $C_d(U_h)\mid C_n(U)$, with no restriction on $h$.

For $U=13\cdot29^b$, the choice $g=5$ covers $\ell\equiv2,3\bmod5$. Together with the second condition this covers 12 of the 16 invertible residue classes modulo 40. Only the four classes $\pm1,\pm9\bmod40$ are missed by those two tests. The first condition and other choices of $g$ can still apply there.

## Verification

* [PellLucasBlocks](../lean/PellLucasBlocks.lean) proves exact composition and the descending reduction. [PellLucasTorus](../lean/PellLucasTorus.lean) verifies both character families, and [ProjectiveTwoBlock](../lean/ProjectiveTwoBlock.lean) proves the size estimate with the stated small-prime side conditions. [LucasSubgroupPolynomial](../lean/LucasSubgroupPolynomial.lean) checks the polynomial bound for coincident signs.
* [PellLucasLayer](../lean/PellLucasLayer.lean) defines the precise quartic uniqueness proposition. [PellLucasAllOdd](../lean/PellLucasAllOdd.lean) proves the result for $5\mid N$ with that proposition as an explicit hypothesis. The other radicands and the classification of exceptional indices are covered by the written proof.
* [PellLucasLocal](../lean/PellLucasLocal.lean) proves the local test and the benchmark residue-class version with no external hypothesis.
* The [PARI/GP replay](../scripts/pell_descending.gp) checks 1,831 parameter-index pairs, 2,102 prime-power steps and 2,626 character transfers. It includes 249 nonsplit single-prime cases, the reordered index 21, the index 49 computation and the small exceptions.
