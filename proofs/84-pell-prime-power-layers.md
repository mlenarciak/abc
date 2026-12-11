# Quadratic growth of the exterior squarefree product in Pell coefficients

Let $U\ge1$ be an integer. Put $N=U^2+1$, $\varepsilon=U+\sqrt N$, and write

$$
 \varepsilon^j=U_j+S_j\sqrt N,\qquad
 C_j=\prod_{\substack{q\ {\rm prime},\ q\nmid N\\v_q(S_j)\ {\rm odd}}}q .
$$

Write $S_j(V)$ for the same coefficient with initial parameter $V$, so $S_j=S_j(U)$. For positive $d$ define

$$
 L(d)=\prod_{p^a\parallel d}p^{a(a+1)}
     =\prod_{p^a\parallel d}\prod_{i=1}^{a}(p^i)^2 .
$$

**Theorem.** Suppose $d,h$ are positive and odd, and every prime divisor of $d$ divides $N$. Then there exist positive integers $c,z$ with

$$
 \boxed{S_{hd}=S_h d c z^2,\quad c\ \text{squarefree},\quad
 (c,NS_h)=1,\quad C_{hd}=C_h c,\quad c\ge L(d)\ge d^2.}
$$

The hypotheses allow shared prime divisors of $h$ and $d$. In particular, if $p$ is an odd prime dividing $N$, then $C_{p^a}\ge p^{a(a+1)}$. This holds whether or not $p^2\mid N$.

For the benchmark take $U=13\cdot29^b$ and any qualifying $p$. At $n=p$, the product of primes outside $N$ ramifying in the simplest quartic field at parameter $4U_p$ is at least $p^2\ge29^{3b/2}$. Indeed [Note 83](83-integral-simplest-quartics.md) identifies precisely these primes through the parity of $v_q(S_p)$, since $2\mid N$. The bound concerns a field at a higher Pell index. It supplies **no** prime in the original cofactor $N/p^2$. No bound on the height of that cofactor follows here.

## A finite-field lemma

Let $\chi$ be the quadratic character of $\mathbf F_q$ with $\chi(0)=0$, where $q\equiv1\bmod4$. Suppose $G\subset\mathbf F_q^\times$ is cyclic of odd order $P$ and for one $s\in\{1,-1\}$

$$
                   \chi(1+x)=s\quad(x\in G,\ x\ne 1).
$$

Then **$q\ge P^2$**, with no condition on $\chi(2)$.

On one nonzero representative of each line in $\mathbf F_q^2$ form the matrix

$$
                 A_{xy}=\chi(x_1y_2+x_2y_1).
$$

It satisfies $A^{\mathsf T}A=qI$. Each column has a single zero and $q$ signs. For distinct columns their two linear forms give coordinates on the vector space, so the sum of character products over the space vanishes. Removing zero and dividing by $q-1$ gives the inner product on lines, since rescaling the row representative has no effect on a product of two entries.

Use $(x,1)$ for $x\in G$, together with the two coordinate axes. Every $x\in G$ is a square because $P$ is odd. Hence the block on $G$ has diagonal $\chi(2)$ and off-diagonal $s$. Both axes pair with all of $G$ by $+1$ and with one another by $+1$, with zero diagonal. The Lean proof uses the same representatives rescaled to $(x,x^{-1})$ and reindexed by squaring.

Give the group weight one, each axis weight $s$ and all other lines zero. Each row on $G$ returns $(P+1)s+\chi(2)$ and each axis returns $P+s$. The squared norm on those rows alone gives

$$
 q(P+2)\ \ge\ P^3+2(P-1)^2=(P+2)(P^2-4)+10 .
$$

Thus $q>P^2-4$. Both $q$ and $P^2$ are one modulo four, proving the lemma. The rounding assumption matters. For $G=\{1,2,4\}$ in $\mathbf F_7^\times$ the two nonidentity signs are negative and $7<9$.

## The contribution at one prime power

Let $p$ be any odd prime dividing $N$ and put $P=p^{a+1}$, $k=p^a$, $V=U_k$. The norm and composition identities give

$$
 M=V^2+1=NS_k^2,\qquad H=S_P/S_k=S_p(V).
$$

Since $p\mid M$ we have $p\equiv1\bmod4$, hence $p\ge5$. Expanding the second coefficient of $(V+\sqrt M)^p$ gives

$$
 H\equiv pV^{p-1}\pmod M,\qquad H\equiv p\pmod{p^2}.
$$

In the second congruence the first correction is $\binom p3 V^{p-3}M$, divisible by $p^2$, and the terms of higher order contain $M^2$. Apply Fermat's theorem to $V^{p-1}$. This also extends the $4p^{v_p(n)}+1$ witness of [Note 83](83-integral-simplest-quartics.md) to $p\mid N$, since that argument uses only these two congruences at $V=U_{n/p}$.

Write $B=H/p$. It is one modulo $p$ and coprime to $M$, by the first congruence and $(V,M)=1$. It is nonsquare, since otherwise $p S_p(V)=p^2B$ would be a square, contrary to the supported Jacobi test in Note 83.

For a prime $q\mid B$, oddness of $S_P$ gives $q\ne2$, and $U_P^2+1=NS_P^2$ gives $q\equiv1\bmod4$. Put $\alpha=U+w$, $\beta=U-w$ where $w^2=N$ in an algebraic closure of $\mathbf F_q$. Then $\alpha\beta=-1$ and $w\ne0$. For $\rho=\alpha/\beta$,

$$
             \rho^j=1\ \Longleftrightarrow\ q\mid S_j .
$$

The order divides $P$ and does not divide $k$, so it is exactly $P$. Frobenius fixes or exchanges $\alpha,\beta$, giving $P\mid q-1$ or $P\mid q+1$. In particular $q>P$ because both neighbors of $q$ are even and $P$ is odd.

Write $B=c z^2$. The nonsquare test excludes $c=1$, and composite $c$ exceeds $P^2$ since all its prime factors exceed $P$. It remains to handle **one prime** $c=q$. Each prime of $z$ is $\pm1\bmod p$, so $q\equiv B\equiv1\bmod p$. This forces $P\mid q-1$. The algebra therefore splits, since otherwise $P\mid q+1$. Choose $w\in\mathbf F_q$.

## Transferring a Jacobi symbol to the subgroup

Suppose $H=p q z^2$. For any positive odd $r$ coprime to $p$, the Jacobi identity in Note 83 gives

$$
 1=\left(\frac{S_r}{S_P}\right)
   =\left(\frac{S_r}{S_k}\right)
    \left(\frac{S_r}{p}\right)
    \left(\frac{S_r}{q}\right)
    \left(\frac{S_r}{z}\right)^2.
$$

The first factor is one. The second equals $(r/p)$ by $S_r\equiv rU^{r-1}\bmod p$. None of the factors vanishes, so $\chi(S_r)=(r/p)$. Comparing $r$ with $2r+P$ now gives

$$
 \chi(1+\rho^r)=(2/p),\qquad
 S_{2r+P}=\beta^{r+P}(1+\rho^r)S_r\quad\text{in }\mathbf F_q.
$$

Here $\rho^P=1$ and $r+P$ is even. For even $r$ coprime to $p$ use $r+P$.

To include **every** $r$ with $P\nmid r$, put $e=p^{v_p(r)}$. Then $e\mid k$. Replace $U$ by $U_e$, $P$ by $P/e$, $k$ by $k/e$ and $r$ by $r/e$. The quotient $H$ is unchanged by composition. The new radicand $NS_e^2$ is divisible by $p$, while $q\nmid S_e$ by the exact order $P$. Choosing $w'=S_e w$ gives the new ratio $\rho^e$. Thus the displayed sign holds throughout the nonidentity elements of $\langle\rho\rangle$. The finite-field lemma proves $q\ge P^2$.

## Multiplication and verification

Choose $c$ squarefree at each step. The new $c$ is coprime to $NS_k$, so its primes are disjoint from all earlier contributions. Multiplying the inequalities for $p,p^2,\ldots,p^a$ gives $p^{a(a+1)}$. For a product of prime powers, use

$$
              S_{ij}=S_i S_j(U_i),\qquad U_i^2+1=NS_i^2
              \quad(i\text{ odd}).
$$

Every prime of the next multiplier still divides the new radicand. The newly counted primes avoid the entire preceding term. This gives the theorem first at $h=1$ and then at any odd $h$ by taking initial parameter $U_h$. Only the supported factor $d$ and a square remain besides $S_h$ and $c$, so the equality for $C_{hd}$ is exact.

* [PellLucasRank](../lean/PellLucasRank.lean) proves the prime-index congruence and both Frobenius alternatives.
* [ProjectiveCharacterEnergy](../lean/ProjectiveCharacterEnergy.lean) proves the character inequality for arbitrary subsets of projective lines. [SplitCharacterSubgroup](../lean/SplitCharacterSubgroup.lean) derives the subgroup bound with both signs of the diagonal.
* [PellLucasPrime](../lean/PellLucasPrime.lean) proves the transfer and prime-power bounds. [PellLucasSupported](../lean/PellLucasSupported.lean) proves the theorem, including the exact exterior factorization and product bound. The field interpretation is a written application of Note 83.
* [PARI/GP](../scripts/pell_supported.gp) checks 134 prime-power steps, with 107 multiple-witness cases and 27 singletons, including six at index 25. At $U=22$ the single prime at the step from 5 to 25 is $149474313158902788663957221341501$. The mixed controls use $U=8$, $N=65$ and both orders of the prime factors. The repeated-prime control at $U=2$, $d=125$ has lower bound $5^{12}=244140625$.
* [Python](../scripts/split_character_matrix.py) tests 1,140 subgroup orders over primes $q\le5000$, $q\equiv1\bmod4$, obtaining 121 constant cases with equal signs and 144 with opposite signs. It checks 504,360 Gram matrix entries for the constant cases through 281 and separately verifies the example at 7.
