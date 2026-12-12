# Large square divisors in short progressions

Let $x=29^b,\ F_b=169x^2+1$. Suppose $p>0$ is any integer with $p^2\mid F_b$ and put $\theta_b=(\log p)/(\log x)$.

**At the benchmark threshold.** For every $\epsilon>0$ there is a uniform bound on the number of exponents $b\in[B,2B]$ with
$$
           p^4\ge x^3,\quad P\le p\le2P,\quad p\equiv c\bmod q,
           \qquad q>P^{1/4+\epsilon}.
$$
The bound does not depend on $B,P,c,q$, for $B,P\ge1$ and $q$ a positive integer. An arbitrary arithmetic progression of at most $P^{3/4-\epsilon}$ terms in $[P,2P]$ has the same property. Primality is unnecessary. The assertion counts distinct exponents. With the size condition $p\ge x^{3/4}$, only boundedly many distinct prime choices are possible at any one exponent, by multiplication.

The same proof treats polynomial centers of arbitrary height, odd powers including cubes, and Gaussian squares. It gives no bound independent of $B$ for the union over all progressions.

## 1. Statement and localization

Use either of the following settings. Absolute value in the second row is complex modulus. The variable $p$ denotes the square divisor's base in the indicated ring.

| Ring $\mathcal O$ | $\tau$ | Divisibility | $\theta_b$ |
|---|---:|---|---|
| $\mathbf Z$ | $1$ | $p^2\mid169x^2+1,\ p>0$ | $\log p/\log x$ |
| $\mathbf Z[i]$ | $1/2$ | $p^2\mid 13x+i$ | $2\log\lvert p\rvert/\log x$ |

Fix $0<\theta_0\le1$, $\epsilon>0$, integers $a\ge0,\ e\ge1$, and an odd integer $s\ge1$ with $s(1-\theta_0)<1$. Let $B'$ be any one of $B,\ldots,B+e-1$ for $B$ a positive integer. Work with $b\in[B,2B]$, $b\equiv B'\bmod e$, setting $z_b=29^{(b-B')/e}$.

**Theorem.** There are $\eta>0$ and $K$, depending only on the fixed parameters, with the following property. Take $q\ne0$ in $\mathcal O$, and $A,C\in\mathcal O[Y,Z]$ of degree at most $a$ in each variable, $C\ne0$. At most $K$ distinct such $b$ admit $p$ as in the table and $j\in\mathcal O$ satisfying
$$
    \theta_b\ge\theta_0,\quad 0<|C(b,z_b)|\le x^\eta,\quad
    C(b,z_b)p^s=A(b,z_b)+qj,\quad
    |j|\le x^{s\tau\theta_b^2-\epsilon}.
    \tag{1}
$$
There are no coefficient restrictions on $A,C$, or size restrictions on $q$. All parameters other than $\theta_0,\epsilon,a,e,s$ can vary with the band. The opening assertions follow with $s=e=1,\ C=1$, a constant center and $\theta_0=3/4$. Indeed choose the first term in the interval as center for a residue class. Then $|j|\le P^{3/4-\epsilon}$ implies (1) with a possibly smaller positive loss, since $\theta_b\ge3/4$. One may first decrease $\epsilon$ to be less than $3/4$.

**Narrowing the band.** Suppose the theorem fails. Take a sequence of bands with $\eta\to0$ and the number of distinct exponents tending to infinity. Choose one $p$ and $j$ per exponent. We may decrease $\epsilon$ to be smaller than $s\tau\theta_0^2$. Retain subfamilies with cardinality still tending to infinity on which $b/B$ and $\theta_b$ converge uniformly, the latter to $\theta\in[\theta_0,1]$ since $|p|\le(14x)^\tau$. To do so divide the two bounded ranges into a slowly increasing number of cells whose product is little-oh of the number of rows, and pass to a subsequence. Set
$$
 b_*=\min_i b_i,\quad X=29^{b_*},\quad L=\log X,\quad
 t_i=29^{(b_i-b_*)/e},\qquad x_i=Xt_i^e .
$$
Thus $\log t_i=o(L)$, $\log b_i=o(L)$ and $|p_i|=X^{\tau\theta+o(1)}$. Write
$$
 G(Z)=\begin{cases}
     169X^2 Z^{2e}+1&(\mathcal O=\mathbf Z),\\
     13X Z^e+i&(\mathcal O=\mathbf Z[i]),
 \end{cases}
 \quad m_i=G(t_i)/p_i^2,\qquad |m_i|=X^{2\tau(1-\theta)+o(1)}.
$$
We use the letter $i$ both for an index and, in Gaussian expressions, the imaginary unit. Absorb $29^{(b_*-B')/e}$ into the second variable of $A,C$. With $\lambda=s\tau\theta^2-\epsilon<s\tau\theta$, we have
$$
  C(b_i,t_i)p_i^s=A(b_i,t_i)+q j_i,\qquad
  |j_i|\le X^{\lambda+o(1)},\quad 1\le |C(b_i,t_i)|\le X^{o(1)} .
  \tag{2}
$$

We use that any nonzero polynomial in $Y,Z$ of fixed bounded bidegree vanishes on only boundedly many $(b_i,t_i)$, with a bound independent of all coefficients and of $b_*$. Indeed its restriction is a nonzero exponential polynomial $\sum_{h=0}^r P_h(Y) 29^{hY/e}$, absorbing nonzero constants into the $P_h$. If their degrees are at most $s$, the number of distinct real zeros is at most $(r+1)(s+1)-1$. Divide out the lowest exponential and differentiate $s+1$ times to remove its term. Every higher exponential keeps its nonzero polynomial degree, and Rolle's theorem gives the assertion by induction. This also proves nonvanishing as a function. For complex coefficients take a nonzero real or imaginary component.

Consequently the monomials through bidegree $(a,a)$ have full evaluation rank on these pairs. Invert one nonsingular square block. Its minors are $X^{o(1)}$ in modulus and its nonzero integral determinant has modulus at least one. Thus $\|C\|\le X^{o(1)}$, where $\|\cdot\|$ denotes the maximum coefficient modulus after the substitution above.

Let $g=\gcd(q,\operatorname{content} A)$, where the content is the gcd of the integer or Gaussian integer coefficients, with $\operatorname{content}0=0$. By (2), $g$ divides every $C(b_i,t_i)p_i^s$. The gcd of two distinct rows' $p_i,p_l$ divides $29^{2|b_i-b_l|}-1$, by their divisibility conditions. Thus $|g|\le X^{o(1)}$ using any two rows and their two nonzero multipliers.

## 2. A determinant forcing an algebraic equation

Take a large fixed integer $D$, put $E=\lfloor\theta D\rfloor$, and define
$$
 e_j=\max(0,\lceil(E-j)/2\rceil),\qquad R=e_0,\qquad v=\deg G .
$$
For a second fixed integer $H$, consider the columns
$$
                 Y^h Z^k G(Z)^{e_j} T^{j-E}
                 \qquad(0\le h,k\le H,\ 0\le j\le D)
                 \tag{3}
$$
evaluated at $(b_i,t_i,p_i)$. Each entry belongs to $\mathcal O$ since $G(t_i)$ is divisible by $p_i^2$. The log modulus of each entry divided by $L$ is at most
$$
 w_j+o(1),\qquad w_j=\tau(2e_j+\theta(j-E)),\qquad
 \sum_{j=0}^D w_j=\tau\theta(1-\theta)D^2/2+O(D).
 \tag{4}
$$
Indeed $2\sum e_j=E(E+1)/2+\lceil E/2\rceil$.

Write $S=vR+2aD$ and take $H>2S$. We use two changes of columns. For $j=s l+r,\ 0\le r<s$ and $S\le h,k\le H-S$, replace the column by
$$
        Y^{h-lh_0} Z^{k-lk_0-u_j}G(Z)^R T^{r-E}
                  \big(C(Y,Z)T^s-A(Y,Z)\big)^l .
        \tag{5}
$$
At infinity take $u_j=v(R-e_j)$, and let $cY^{h_0} Z^{k_0}$ be the term of $C$ maximizing $(h_0,k_0)$ lexicographically. For divisibility take $u_j=0$ and maximize $(h_0,-k_0)$ instead. These can be different nonzero coefficients $c$.

Both replacements are linear combinations of (3). Expand the power in (5), using $G^{R-e_{j'}}$ in the term of $T$-degree $j'-E\le j-E$. The margin keeps both indices in range. Among the terms of degree $j-E$, the extremal monomial of $C^l G^{R-e_j}$ gives precisely the original position, by the chosen shifts. The changes are triangular in the orders $(j,h,k)$ and $(j,h,-k)$ respectively. The diagonal entry is $c^l\operatorname{lc}(G)^{R-e_j}$ at infinity and $c^lG(0)^{R-e_j}$ for divisibility, with $G(0)$ a unit.

Take any square minor using all columns and call its determinant $D_0$. In the second transformation the changed entries are divisible by $q^l$ since $G(t_i)^R p_i^{-E}$ is integral. If $D_0\ne0$, the transformed determinant is a nonzero multiple of $q^{\sum l}$, the sum running over changed columns. The product of its diagonal factors has modulus at most $X^{o(1)}$. Thus $|D_0|\ge |q|^{\sum l} X^{-o(1)}$, even if some $p_i$ share factors with $q$.

At infinity divide out the diagonal of the first transformation. Each changed entry then has modulus at most
$$
  X^{\,\tau(2R+(r-E)\theta-2(R-e_j))+\lambda l+o(1)}\,|q|^l
          =X^{\,w_j-(s\tau\theta-\lambda)l+o(1)}\,|q|^l
$$
by (2), since $|\operatorname{lc}(G)|=X^{2\tau+o(1)}$. The Leibniz expansion bounds $|D_0|$ with the same factor $|q|^{\sum l}$, which cancels whatever the size of $q$. Thus a nonzero minor would give
$$
   0\le (H+1)^2\sum_j w_j
       -(H+1-2S)^2(s\tau\theta-\lambda)
          \sum_{j=0}^D\lfloor j/s\rfloor+o(1).
$$
Since $s\tau\theta-\lambda=s\tau\theta(1-\theta)+\epsilon$ and the last sum is $D^2/(2s)+O_s(D)$, choose $D$ sufficiently large and then $H$ sufficiently large. This is impossible for all large bands.

The columns are independent as rational functions. Their rank defect, after multiplication by $T^E$, gives a nonzero polynomial over the fraction field $K_0$ of $\mathcal O$ in $Y,Z,T$, of bounded multidegree, vanishing at all points. Choose an irreducible factor $Q(Y,Z,T)$ still containing an unbounded number of points, pass to fixed multidegrees and retain these points. The exponential zero bound forces $d=\deg_T Q>0$. The polynomial is allowed to change at every band.

## 3. A coefficient bound for integer points with small parameters

For a polynomial $P$ over $K_0$ let $h(P)$ be the logarithm of the maximum coefficient modulus after choosing a primitive integral representative. For any polynomial $C$ write $\|C\|$ for its actual maximum coefficient modulus.

Here $r,s,e$ are local degree indices for the lemma only.

**Lemma.** Let $P(Y,Z,T)$ be irreducible over $K_0$, of fixed multidegree $(r,s,e)$, $e>0$. Suppose $P(b_i,t_i,z_i)=0$ on an unbounded number of the points of §1, where the $z_i$ belong to $K_0$, written as reduced fractions with $\log\max(|\operatorname{num}z_i|,|\operatorname{den}z_i|)\le(\mu+o(1))L$. Then
$$
                         h(P)\le(e\mu+o(1))L .
                         \tag{6}
$$
If all $z_i$ belong to $\mathcal O$, each coefficient polynomial $P_j(Y,Z)$ of $T^j$ in the primitive integral representative satisfies
$$
                      \|P_j\|\le X^{(e-j)\mu+o(1)} .
                      \tag{7}
$$

**Proof.** Evaluate all monomials of multidegrees at most $H',H',D'$ for fixed sufficiently large $H',D'$. The kernel consists of all multiples of $P$ in that box. Otherwise the resultant in $T$ of $P$ with a polynomial not divisible by it is a nonzero polynomial in $Y,Z$ of bounded degree with unboundedly many zeros $(b_i,t_i)$, excluded in §1. The kernel dimension and the rank are respectively
$$
  m'=(H'-r+1)(H'-s+1)(D'-e+1),\qquad
  n'=(H'+1)^2(D'+1)-m' .
$$
The vector of maximal minors of the coefficient matrix of the $m'$ monomial multiples of the primitive $P$ has gcd one. Indeed these rows stay independent modulo every prime of $\mathcal O$, by injectivity of multiplication by a nonzero polynomial after reduction. The logarithm of the maximum modulus of the minors is $m'h(P)+O_{H',D'}(1)$. To see this normalize the coefficient maximum to one. The maximum absolute minor is continuous and positive on this compact coefficient set, again by injectivity of multiplication.

By complementary minors, this vector is proportional up to signs and reindexing to the vector of maximal minors of $n'$ independent evaluation rows. This follows by reducing a nonsingular column block of the latter matrix to the identity and writing out the kernel. Clear each evaluation denominator with its $D'$-th power. The logarithm of the largest minor of this integral matrix is at most $n'D'(\mu+o(1))L$, by the small heights of both parameters. The primitive vector therefore gives
$$
                    \limsup h(P)/L\le n'D'\mu/m' .
$$
Let $H'\to\infty$ first, giving $eD'\mu/(D'-e+1)$, and then $D'\to\infty$. This proves (6).

For inputs in $\mathcal O$, $P_0=0$ would give $P=T$ up to scaling, for which (7) holds. Otherwise take a nonzero integral coefficient $c_0$ of $P_0$. Among any $M$ fixed nonassociate prime elements there is $\ell$ with $v_\ell(c_0)\log|\ell|\le(e\mu+o(1))L/M$. Choose $u$ a power of $\ell$ with $|u|\le X^\mu<|\ell u|$. The polynomial $P(Y,Z,uT)$ vanishes at points with last coordinate $z_i/u$ of logarithmic height at most $(\mu+o(1))L$. Its content can involve only $\ell$ and divides $c_0$. Applying (6) to it yields
$$
        \log(|u|^j\|P_j\|)\le(e\mu+e\mu/M+o(1))L\qquad(P_j\ne0).
$$
Let $M$ tend to infinity to obtain (7).

We also use that for polynomials of bounded multidegrees the coefficient maximum of a product is comparable to the product of the coefficient maxima, with constants depending only on the multidegrees. This follows by compactness after normalizing both maxima to one.

## 4. Missing odd coefficients

Use primitive integral representatives. The coefficient $Q_0$ of $T^0$ is nonzero, since $p_i\ne0$. By (7) with $\mu=\tau\theta$,
$$
                  \|Q_j\|\le X^{(d-j)\tau\theta+o(1)} .
                  \tag{8}
$$
Consider over $K_0(Y,Z)$ the conjugates of $G(Z)/T^2$ as $T$ runs through the roots of $Q$. Let $P(Y,Z,M)$ be the polynomial with those $d$ roots counted with multiplicity, taken primitive over $\mathcal O[Y,Z]$. It is a power of one irreducible equation, and its multidegrees are bounded by elimination. We have
$$
       Q(Y,Z,T)Q(Y,Z,-T)=\Lambda T^{2d}P(Y,Z,G/T^2)
       \tag{9}
$$
for a nonzero rational function $\Lambda$ of $Y,Z$. The irreducible factor of $P$ vanishes at $(b_i,t_i,m_i)$, by substitution and clearing the powers of $T$. Indeed the substituted polynomial after clearing is divisible by $Q$ over the fraction field, hence over the polynomial ring by primitivity. Using (6) on that factor and raising to the corresponding power gives
$$
                           h(P)\le(2\tau d(1-\theta)+o(1))L .
                           \tag{10}
$$

The polynomial $G$ is irreducible over $K_0[Y,Z]$. In the Gaussian case, its reciprocal is Eisenstein at a prime above 13. In the rational case, over $\mathbf Q(i)$ it is a product of the Gaussian polynomial and its conjugate, irreducible and exchanged by conjugation. Put $v_G=\operatorname{ord}_G$. For any nonzero integral coefficient polynomial $D_0$ divisible by $G^r$ over $K_0[Y,Z]$, Gauss's lemma and the product bound give $\|D_0\|\gg X^{2\tau r}$. Thus
$$
                  v_G(Q_0)\le d\theta/2,\qquad v_G(P_0)\le d(1-\theta)
$$
for large bands, by integrality of the orders. Comparing the constant and top coefficients of (9) gives
$$
                2v_G(Q_0)+v_G(P_0)=d+2v_G(Q_d)+v_G(P_d)\ge d .
$$
Consequently equality holds throughout. In particular $m=d\theta/2$ is a positive integer, $v_G(Q_d)=v_G(P_d)=0$, and $v_G(\Lambda)=2m-d$.

Assign weight $1/2$ to $T$, so the weighted order is the minimum over $j$ of $v_G(D_j)+j/2$ for the nonzero coefficients $D_j$. This order is additive on products, since the least indices attaining the minima give the unique minimizing pair at their summed index. The weighted order of the right side in (9) is $v_G(\Lambda)+d=2m$, using $v_G(P_d)=0$. Therefore
$$
              v_G(Q_j)\ge m-\lfloor j/2\rfloor\qquad(Q_j\ne0).
$$
For $j$ odd, a nonzero $Q_j$ requires $2m-j+1\le (d-j)\theta$ by (8). This gives
$$
      Q_j=0\qquad(1\le j\le d,\ j\text{ odd},\ j(1-\theta)<1).
      \tag{11}
$$
For a root $T$ of $Q$, the trace of $T^{-s}$ to $K_0(Y,Z)$ is zero. Indeed the formal series $Q'(W)/Q(W)$ in the last variable has coefficient of $W^{s-1}$ equal to minus the sum of the reciprocal $s$-th powers of the roots. By (11) and $s(1-\theta)<1$, the series of $1/Q(W)$ is even through degree $s$, and $Q'(W)$ is odd through degree $s-1$. This also works for $s>d$.

**Independent consequence.** The conclusion of this section uses no progression assumption once $Q$ exists. For distinct exponents in a shrinking relative window with $\theta_b\to\theta$, an irreducible moving equation of bounded multidegree in $b_i,t_i,p_i$ cannot persist through unboundedly many rows unless $d\theta/2$ is an integer and (11) holds. At $\theta=3/4$ the degree in the divisor variable must be a multiple of eight, and both its linear and its cubic coefficient vanish. At $\theta=1$ every odd coefficient vanishes.

## 5. Contradiction for short progressions

Let $R(Y,Z,J)$ be the primitive irreducible equation of
$$
                 J=(CT^s-A)/q
$$
over $K_0(Y,Z)$ for a root $T$ of $Q$. Write $h=\deg_J R>0$. The multidegrees are bounded by taking a resultant. The same divisibility argument as in §4 shows that $R$ vanishes at $(b_i,t_i,j_i)$. By (7),
$$
                   \|R_l\|\le X^{(h-l)\lambda+o(1)},\qquad
                   1\le\|R_h\|\le X^{o(1)} .
$$
At $J=-A/q$, the value of $R$ is nonzero, since $C\ne0$ and none of the conjugates of $T$ is zero. Its logarithmic derivative in $J$ vanishes there. Indeed the sum of the inverses of the differences from the roots equals the trace in §4 times $-q/C$ divided by the common multiplicity $d/h$. In particular $h\ge2$ and
$$
               \sum_{l=1}^h l(-A)^{l-1} q^{h-l} R_l=0 .
               \tag{12}
$$
Reducing coefficientwise modulo $q$ shows $q\mid h A^{h-1} R_h$. The minimum valuation of the coefficients of a product is the sum of the minima, by reduction after dividing out the two contents. Thus $q$ divides every coefficient of $h g^{h-1}R_h$ for $g$ from §1. This remains true for $A=0$, since then $g$ is associated to $q$. Hence $|q|\le X^{o(1)}$.

Equation (2) and $\lambda<s\tau\theta$ now imply $|A(b_i,t_i)|=X^{s\tau\theta+o(1)}$, forcing $\|A\|\ge X^{s\tau\theta-o(1)}$. The last summand of (12) has coefficient maximum $\gg\|A\|^{h-1}$ by the product bound. Each remaining summand has maximum at most a constant times
$$
           \|A\|^{h-1}\, X^{-(h-l)(s\tau\theta-\lambda)+o(1)} .
$$
Their sum cannot cancel the last summand. This contradiction proves the theorem.

## 6. Checks

[ShortProgressions.lean](../lean/ShortProgressions.lean) checks the two-sided order squeeze, the missing odd coefficient comparison, the boundary divisibility by eight, the strict limiting determinant inequality, the content truncation at a prime and the odd trace induction given the coefficient recurrence from the logarithmic derivative. The determinant argument, elimination and passage to the limit are written proofs.

[Exact controls](../scripts/short_progressions.py) check an 18-row minor modulo $1000003$ at actual prime-square divisibilities, all below the benchmark prime cutoff. Both the original and the divisibility determinants are $794381$, and the archimedean change gives $604768$, including its predicted diagonal factor. The script also checks 216 bivariate expansions, 144 divisibilities including primes dividing $q$, 1,890 weights, eight strict determinant comparisons, 87,740 weighted orders, 1,600 model identities, and 2,980 content comparisons. With nonconstant $C$ it tests 240 columns for $s=1,3,5$ and $e=1,3$ in the two settings, tracking 49,840 positions, and separately checks 141 finite-field trace examples.
