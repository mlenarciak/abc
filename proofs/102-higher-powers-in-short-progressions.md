# Power divisors in short progressions along exponential sequences

Let $F(Y,Z)$ be squarefree as a polynomial in $Z$ over $\mathbf Q(Y)$, with $F(Y,0)\ne0$. We bound the number of exponents $b\in[B,2B]$ for which $F(b,\beta^b)$ admits a large power divisor whose base belongs to a short arithmetic progression. The center may move polynomially with $b$ and $\beta^b$. The proof uses integer determinants twice. The first produces an equation varying with the interval. The second bounds its coefficients sharply enough to force the vanishing of reciprocal power traces. No primality or irreducibility hypothesis on the values is needed.

## 1. The square case and the general theorem

Consider first the integer sequence $169\cdot29^{2b}+1$, and set $x=29^b$.
**Corollary 1.** For every $\epsilon>0$ the number of distinct $b\in[B,2B]$ admitting an integer $P\le p\le2P$ with
$$
           p^2\mid 169x^2+1,\qquad p^4\ge x^3,\qquad p\equiv c\bmod q
$$
is bounded uniformly in $B,P,c,q$, provided $q>P^{1/4+\epsilon}$ and $B,P\ge1$. The same holds for any single progression of at most $P^{3/4-\epsilon}$ terms in $[P,2P]$.

The corollary restricts concentration in one progression. It leaves open whether the first two conditions can occur for infinitely many $b$.

Let $\mathcal O=\mathbf Z$ or $\mathbf Z[i]$, with fraction field $K$, and use ordinary modulus. Fix a positive integer $\beta\ge2$ and a polynomial $F(Y,Z)\in\mathcal O[Y,Z]$, of positive degree $\ell$ in $Z$, squarefree in $K(Y)[Z]$, with $F(Y,0)\ne0$. For $x_b=\beta^b$ and $p\in\mathcal O$ satisfying $p^\kappa\mid F(b,x_b)\ne0$, $\kappa\ge2$, put
$$
             \sigma=\ell/\kappa,\qquad
             \theta_b=\frac{\log|p|}{\sigma\log x_b}.
$$
Fix $0<\theta_0\le1,\ \epsilon>0$, integers $a\ge0,\ e\ge1$, and a positive integer $s$ such that
$$
                          s\theta_0>\kappa\lfloor s/\kappa\rfloor .
                          \tag{1}
$$
Every $1\le s<\kappa$ works. When $\kappa=2,\ \theta_0=3/4$, the choices are $s=1,3$.

**Theorem 2.** There exist constants $\eta>0$ and $K_1$ depending only on the fixed data above. For any positive integer $B$, take $B'\in\{B,\ldots,B+e-1\}$ and consider $b\in[B,2B]$ with $b\equiv B'\bmod e$. Set $z_b=\beta^{(b-B')/e}$. Choose $q\ne0$ in $\mathcal O$ and $A,C\in\mathcal O[Y,Z]$ of degree at most $a$ in each variable. At most $K_1$ distinct such $b$ admit $p$ as above and $j\in\mathcal O$ with
$$
 \begin{gathered}
   \theta_b\ge\theta_0,\qquad 0<|C(b,z_b)|\le x_b^\eta,\\
   C(b,z_b)p^s=A(b,z_b)+qj,\qquad |j|\le x_b^{s\sigma\theta_b^2-\epsilon}.
 \end{gathered}                                                    \tag{2}
$$

There is no bound on $q$ or the coefficients of $A,C$. For Corollary 1, take $e=s=C=1$ and the first term in the interval as center. Decrease $\epsilon$ first if needed. Since $P\le p$, a progression of the indicated length gives (2) with loss at least $3\epsilon/4$. The modulus condition gives that length up to an additive constant. The Gaussian instance $F=13Z+i,\ \kappa=2$ gives $\sigma=1/2$ and $\theta_b=\log\mathrm Np/\log x_b$.

## 2. A small set of parameters

Suppose the theorem fails. Take a sequence of bands with $\eta\to0$ and the number of distinct exponents tending to infinity. Choose one $p$ and $j$ per exponent. We can decrease $\epsilon$ to be smaller than $s\sigma\theta_0^2$. The leading term of the fixed polynomial gives $\log|F(b,x_b)|=(\ell+o(1))\log x_b$. Retain subfamilies with cardinality still tending to infinity on which $b/B$ and $\theta_b$ converge uniformly, the latter to $\theta\in[\theta_0,1]$. For instance divide the two bounded ranges into a slowly increasing number of cells whose product is little-oh of the number of rows, and pass to a subsequence. Set
$$
 \begin{gathered}
 b_*=\min_i b_i,\quad X=\beta^{b_*},\quad L=\log X,\quad
 t_i=\beta^{(b_i-b_*)/e},\qquad G(Y,Z)=F(Y,X Z^e),\\
 |p_i|=X^{\sigma\theta+o(1)},\qquad
 m_i=G(b_i,t_i)/p_i^\kappa,\qquad |m_i|=X^{\ell(1-\theta)+o(1)} .
 \end{gathered}
$$
Thus $\log t_i=o(L)$, $\log b_i=o(L)$. Absorb $\beta^{(b_*-B')/e}$ into the second variable of $A,C$. With $\lambda=s\sigma\theta^2-\epsilon<s\sigma\theta$ we have
$$
    C(b_i,t_i)p_i^s=A(b_i,t_i)+q j_i,\quad
    |j_i|\le X^{\lambda+o(1)},\qquad 1\le|C(b_i,t_i)|\le X^{o(1)}.
    \tag{3}
$$

A nonzero polynomial in $Y,Z$ of bounded bidegree vanishes on only boundedly many $(b_i,t_i)$, independently of its coefficients. Restricting to these arguments gives an exponential polynomial $\sum_{h=0}^r P_h(Y) \beta^{hY/e}$, absorbing nonzero constants into the $P_h$. If their degrees are at most $s'$, the number of distinct real zeros is at most $(r+1)(s'+1)-1$. Divide out the lowest exponential and differentiate $s'+1$ times to remove its term. Every higher exponential keeps its nonzero polynomial degree, and Rolle's theorem gives the assertion by induction. For complex coefficients take a nonzero real or imaginary component.

Thus the monomials through bidegree $(a,a)$ have full evaluation rank on these pairs. Invert one nonsingular square block. Its minors are $X^{o(1)}$ in modulus and its integral determinant has modulus at least one. Hence $\|C\|\le X^{o(1)}$, where $\|\cdot\|$ denotes the maximum coefficient modulus after substitution.

**Lemma 3.** For $g=\gcd(q,\operatorname{content} A)$ in $\mathcal O$, with $\operatorname{content}0=0$, one has $|g|\le X^{o(1)}$.

**Proof.** For large $B$ and any $b$ in the band, every nonzero coefficient polynomial $F_j(b)$ of $Z^j$ has size comparable to $B^{d_j}$, where $d_j=\deg F_j$. Hence every root of $F(b,Z)$ has modulus comparable to some $B^\rho$, with $\rho$ in a fixed finite set. Indeed at least two terms of largest modulus must be comparable, giving $\rho=(d_j-d_k)/(k-j)$ for some $j\ne k$.

Fix a row $b_i$ and consider the later rows $b_l$. The polynomials
$$
          F(b_i,Z),\qquad F(b_l,\beta^{b_l-b_i} Z)
$$
can have a common root only if $\beta^{b_l-b_i}$ is comparable to $B^{\rho'-\rho}$ for two such exponents. This gives boundedly many possible differences. Choose the first row and a later one outside them. The resultant is a nonzero integer of $\mathcal O$ with modulus $X^{o(1)}$, by the bounded degrees and $b_l-b_i=o(B)$. The gcd of $p_i,p_l$ divides it by evaluation at $Z=\beta^{b_i}$. Finally $g$ divides every $C(b_i,t_i)p_i^s$, so use the two nonzero multipliers in (3).

## 3. A determinant forcing an algebraic equation

Take a large fixed integer $D$, put $E=\lfloor\theta D\rfloor$, and define
$$
 e_j=\max(0,\lceil(E-j)/\kappa\rceil),\qquad R=e_0.
$$
For a second fixed integer $H$, consider the columns
$$
                 Y^h Z^k G(Y,Z)^{e_j} T^{j-E}
                 \qquad(0\le h,k\le H,\ 0\le j\le D)
                 \tag{4}
$$
evaluated at $(b_i,t_i,p_i)$. Each entry belongs to $\mathcal O$ since $G(b_i,t_i)$ is divisible by $p_i^\kappa$. The log modulus of each entry divided by $L$ is at most $w_j+o(1)$, where
$$
 w_j=\ell e_j+\sigma\theta(j-E),\qquad
 \sum_{j=0}^D w_j=\sigma\theta(1-\theta)D^2/2+O(D).
 \tag{5}
$$
Indeed $\sum e_j=E(E+1)/(2\kappa)+O(D)$.

Let $v$ be the larger of the two degrees of $G$. Write $S=vR+2aD$ and take $H>2S$. We use two changes of columns. For $j=s l+r,\ 0\le r<s$ and $S\le h,k\le H-S$, replace the column by
$$
 Y^{h-lh_0-(R-e_j)h_1}Z^{k-lk_0-(R-e_j)k_1} G^R T^{r-E}
                                 (CT^s-A)^l .
 \tag{6}
$$
Here $cY^{h_0}Z^{k_0}$ and $c'Y^{h_1}Z^{k_1}$ are the terms of $C,G$ maximizing $(k,h)$ lexicographically at infinity, and maximizing $(-k,h)$ for divisibility. In the first case $|c'|\asymp X^\ell$, and in the second it is a fixed nonzero constant since $F(Y,0)\ne0$.

Both replacements are linear combinations of (4). Expand the power in (6), using $G^{R-e_{j'}}$ in the term of $T$-degree $j'-E\le j-E$. The margin keeps both indices in range. Among the terms of degree $j-E$, the extremal monomial of $C^l G^{R-e_j}$ gives precisely the original position, by the chosen shifts. The changes are triangular in the orders $(j,k,h)$ and $(j,-k,h)$ respectively. The diagonal entry is $c^l(c')^{R-e_j}$.

Take any square minor using all columns and call its determinant $D_0$. In the second transformation the changed entries are divisible by $q^l$ since $G(b_i,t_i)^R p_i^{-E}$ is integral. If $D_0\ne0$, the transformed determinant is a nonzero multiple of $q^{\sum l}$, the sum running over changed columns. The product of its diagonal factors has modulus at most $X^{o(1)}$. Thus $|D_0|\ge |q|^{\sum l} X^{-o(1)}$, even if some $p_i$ share factors with $q$.

At infinity divide out the diagonal of the first transformation. Each changed entry then has modulus at most
$$
  X^{\,\ell R+\sigma(r-E)\theta-\ell(R-e_j)+\lambda l+o(1)}\,|q|^l
          =X^{\,w_j-(s\sigma\theta-\lambda)l+o(1)}\,|q|^l
$$
by (3). The Leibniz expansion bounds $|D_0|$ with the same factor $|q|^{\sum l}$, which cancels whatever the size of $q$. Thus a nonzero minor would give
$$
   0\le (H+1)^2\sum_j w_j
       -(H+1-2S)^2(s\sigma\theta-\lambda)
          \sum_{j=0}^D\lfloor j/s\rfloor+o(1).
$$
Since $s\sigma\theta-\lambda=s\sigma\theta(1-\theta)+\epsilon$ and the last sum is $D^2/(2s)+O_s(D)$, choose $D$ sufficiently large and then $H$ sufficiently large. This is impossible for all large bands.

The columns are independent as rational functions. Their rank defect, after multiplication by $T^E$, gives a nonzero polynomial in $K[Y,Z,T]$ of bounded multidegree vanishing at all points. Choose an irreducible factor $Q(Y,Z,T)$ still containing an unbounded number of points, pass to fixed multidegrees and retain these points. The exponential zero bound forces $d=\deg_T Q>0$. Although $Q$ can change at every band, its coefficients are constrained by the height of the points.

## 4. A coefficient bound for integer points with small parameters

For a polynomial $P$ over $K$ let $h(P)$ be the logarithm of the maximum coefficient modulus after choosing a primitive integral representative. For any polynomial $C$ write $\|C\|$ for its actual maximum coefficient modulus.

Here $r,s,e$ are local degree indices for the lemma only.

**Lemma 4.** Let $P(Y,Z,T)$ be irreducible over $K$, of fixed multidegree $(r,s,e)$, $e>0$. Suppose $P(b_i,t_i,z_i)=0$ on an unbounded number of the points of Section 2, where the $z_i$ belong to $K$, written as reduced fractions with $\log\max(|\operatorname{num}z_i|,|\operatorname{den}z_i|)\le(\mu+o(1))L$. Then
$$
                         h(P)\le(e\mu+o(1))L .
                         \tag{7}
$$
If all $z_i$ belong to $\mathcal O$, each coefficient polynomial $P_j(Y,Z)$ of $T^j$ in the primitive integral representative satisfies
$$
                      \|P_j\|\le X^{(e-j)\mu+o(1)} .
                      \tag{8}
$$

**Proof.** Evaluate all monomials of multidegrees at most $H',H',D'$ for fixed sufficiently large $H',D'$. The kernel consists of all multiples of $P$ in that box. Otherwise the resultant in $T$ of $P$ with a polynomial not divisible by it is a nonzero polynomial in $Y,Z$ of bounded degree with unboundedly many zeros $(b_i,t_i)$, excluded in Section 2. The kernel dimension and the rank are respectively
$$
  m'=(H'-r+1)(H'-s+1)(D'-e+1),\qquad
  n'=(H'+1)^2(D'+1)-m' .
$$
The vector of maximal minors of the coefficient matrix of the $m'$ monomial multiples of the primitive $P$ has gcd one. Indeed these rows stay independent modulo every prime of $\mathcal O$, by injectivity of multiplication by a nonzero polynomial after reduction. The logarithm of the maximum modulus of the minors is $m'h(P)+O_{H',D'}(1)$. To see this normalize the coefficient maximum to one. The maximum absolute minor is continuous and positive on this compact coefficient set, again by injectivity of multiplication.

By complementary minors, this vector is proportional up to signs and reindexing to the vector of maximal minors of $n'$ independent evaluation rows. This follows by reducing a nonsingular column block of the latter matrix to the identity and writing out the kernel. Clear each evaluation denominator with its $D'$-th power. The logarithm of the largest minor of this integral matrix is at most $n'D'(\mu+o(1))L$, by the small heights of both parameters. The primitive vector therefore gives
$$
                    \limsup h(P)/L\le n'D'\mu/m' .
$$
Let $H'\to\infty$ first, giving $eD'\mu/(D'-e+1)$, and then $D'\to\infty$. This proves (7).

For inputs in $\mathcal O$, $P_0=0$ would give $P=T$ up to scaling, for which (8) holds. Otherwise take a nonzero integral coefficient $c_0$ of $P_0$. Among any $M$ fixed nonassociate prime elements there is $\ell$ with $v_\ell(c_0)\log|\ell|\le(e\mu+o(1))L/M$. Choose $u$ a power of $\ell$ with $|u|\le X^\mu<|\ell u|$. The polynomial $P(Y,Z,uT)$ vanishes at points with last coordinate $z_i/u$ of logarithmic height at most $(\mu+o(1))L$. Its content can involve only $\ell$ and divides $c_0$. Applying (7) to it yields
$$
        \log(|u|^j\|P_j\|)\le(e\mu+e\mu/M+o(1))L\qquad(P_j\ne0).
$$
Let $M$ tend to infinity to obtain (8).

We also use that for polynomials of bounded multidegrees the coefficient maximum of a product is comparable to the product of the coefficient maxima, with constants depending only on the multidegrees. This follows by compactness after normalizing both maxima to one.

## 5. Restrictions at each factor of the polynomial

Use primitive integral representatives. The coefficient $Q_0$ of $T^0$ is nonzero, since $p_i\ne0$. By (8) with $\mu=\sigma\theta$,
$$
                  \|Q_j\|\le X^{(d-j)\sigma\theta+o(1)} .
                  \tag{9}
$$
Consider over $K(Y,Z)$ the conjugates of $G/T^\kappa$ as $T$ runs through the roots of $Q$. Let $P(Y,Z,M)$ be the polynomial with those $d$ roots counted with multiplicity, taken primitive over $\mathcal O[Y,Z]$. It is a power of one irreducible equation, and its multidegrees are bounded by elimination. We have
$$
  \prod_{\zeta^\kappa=1} Q(Y,Z,\zeta T)=\Lambda T^{\kappa d}P(Y,Z,G/T^\kappa)
       \tag{10}
$$
for a nonzero rational function $\Lambda$ of $Y,Z$. The irreducible factor of $P$ vanishes at $(b_i,t_i,m_i)$, by substitution and clearing the powers of $T$. Indeed the substituted polynomial after clearing is divisible by $Q$ over the fraction field, hence over the polynomial ring by primitivity. Using (7) on that factor and raising to the corresponding power gives
$$
                           h(P)\le(\ell d(1-\theta)+o(1))L .
                           \tag{11}
$$

Let $H$ run over the distinct irreducible divisors of $G$ over $K$ of positive $Z$-degree, in primitive integral representatives. Each occurs once since $F$ is squarefree in $Z$ and its constant coefficient is nonzero. Put
$$
        \gamma_H=\deg_Z(H)/e,\qquad
        v_H=\operatorname{ord}_H,\qquad m_H=v_H(Q_0).
$$
We have $\sum_H\gamma_H=\ell$ and $\|H\|\gg X^{\gamma_H}$. For the latter, factor the fixed polynomial $F(Y,W^e)$ over an algebraic closure and substitute $W=X^{1/e}Z$. Each $H$ is a scalar times one of finitely many subproducts after substitution. Each subproduct has nonzero constant coefficient in $W$. Thus the scalar is bounded below in modulus by integrality of $H(Y,0)$, and a highest power yields the claim. Gauss's lemma and the product bound now give, for every nonzero integral polynomial $D_0$ of bounded multidegree,
$$
                 \|D_0\|\gg X^{\sum_H\gamma_H v_H(D_0)}.
$$

Comparing the constant and top coefficients of (10) gives, separately for every $H$,
$$
      \kappa m_H+v_H(P_0)=d+\kappa v_H(Q_d)+v_H(P_d)\ge d .
$$
Multiply by $\gamma_H$ and sum. The two upper bounds from (9) and (11) add up to precisely $\ell d+o(1)$. The possible orders and degree weights range over fixed finite sets. Thus for all sufficiently large bands there is equality throughout, and
$$
  \sum_H \gamma_H m_H=d\sigma\theta,\quad
  v_H(Q_d)=v_H(P_d)=0,\quad v_H(\Lambda)=\kappa m_H-d .
  \tag{12}
$$
In particular $e d\sigma\theta$ is integral. If $G$ is irreducible, $d\theta/\kappa$ itself is integral.

Give $T$ weight $1/\kappa$. The weighted order of a polynomial is the minimum over its nonzero coefficients $D_j$ of $v_H(D_j)+j/\kappa$. This order is additive on products, since the least indices attaining the minima give the unique minimizing pair at their summed index. To work over the roots of unity, take the order at any irreducible factor of $H$ after extending the constant field. It restricts to $v_H$ since conjugate factors occur with equal multiplicity and $H$ is separable. The right side in (10) has weighted order $v_H(\Lambda)+d=\kappa m_H$, using $v_H(P_d)=0$. Consequently
$$
              v_H(Q_j)\ge m_H-\lfloor j/\kappa\rfloor
                                    \qquad(Q_j\ne0).
$$
Sum with weights $\gamma_H$ and apply (9) and (12). This gives
$$
   Q_j\ne0\quad\Longrightarrow\quad
     d\sigma\theta-\ell\lfloor j/\kappa\rfloor
          \le(d-j)\sigma\theta,\qquad
     j\theta\le \kappa\lfloor j/\kappa\rfloor .
   \tag{13}
$$

**Vanishing trace.**
The allowed indices in (13) are closed under addition, by superadditivity of the floor on sums. Hence the power series $1/Q(W)$ in the last variable has the same support restriction, by geometric expansion at zero. So does $WQ'(W)/Q(W)$. Its coefficient of $W^s$ is minus the sum of the reciprocal $s$-th powers of the roots of $Q$. By (1) and $\theta\ge\theta_0$, this coefficient must vanish.

**A restriction independent of the progression.**
Once a bounded-degree equation through unboundedly many rows is given, this section needs only the localization in Section 2. For the square case $F=169Z^2+1,\ \beta=29$ over $\mathbf Q$, the polynomial $G=169X^2 Z^{2e}+1$ is irreducible. Over $\mathbf Q(i)$ it is a product of two conjugate factors whose reciprocals are Eisenstein at a prime above 13. Thus if $\theta=3/4$, the degree in the divisor variable must be divisible by eight. The linear and cubic coefficients vanish. For $\theta=1$ all odd coefficients vanish.

## 6. Contradiction for short progressions

Let $R(Y,Z,J)$ be the primitive irreducible equation of
$$
                 J=(CT^s-A)/q
$$
over $K(Y,Z)$ for a root $T$ of $Q$. Write $h=\deg_J R>0$. The multidegrees are bounded by taking a resultant. The same divisibility argument as in Section 5 shows that $R$ vanishes at $(b_i,t_i,j_i)$. By (8),
$$
                   \|R_l\|\le X^{(h-l)\lambda+o(1)},\qquad
                   1\le\|R_h\|\le X^{o(1)} .
$$
At $J=-A/q$, the value of $R$ is nonzero, since $C\ne0$ and none of the conjugates of $T$ is zero. Its logarithmic derivative in $J$ vanishes there. Indeed the sum of the inverses of the differences from the roots equals the trace in Section 5 times $-q/C$ divided by the common multiplicity $d/h$. In particular $h\ge2$ and
$$
               \sum_{l=1}^h l(-A)^{l-1} q^{h-l} R_l=0 .
               \tag{14}
$$
Reducing coefficientwise modulo $q$ shows $q\mid h A^{h-1} R_h$. The minimum valuation of the coefficients of a product is the sum of the minima, by reduction after dividing out the two contents. Thus $q$ divides every coefficient of $h g^{h-1}R_h$ for $g$ from Lemma 3. This remains true for $A=0$, since then $g$ is associated to $q$. Hence $|q|\le X^{o(1)}$.

Equation (3) and $\lambda<s\sigma\theta$ now imply $|A(b_i,t_i)|=X^{s\sigma\theta+o(1)}$, forcing $\|A\|\ge X^{s\sigma\theta-o(1)}$. The last summand of (14) has coefficient maximum $\gg\|A\|^{h-1}$ by the product bound. Each remaining summand has maximum at most a constant times
$$
           \|A\|^{h-1}\, X^{-(h-l)(s\sigma\theta-\lambda)+o(1)} .
$$
Their sum cannot cancel the last summand. This contradiction proves the theorem.

## 7. Verification

[PowerProgressions.lean](../lean/PowerProgressions.lean) checks the finite weighted order squeeze, (13) from the order and size inequalities, the addition rule for the allowed indices, and Newton's recurrence for a product of linear factors over a field. In particular, the reciprocal power sum vanishes under the support restriction without an assumed recurrence. In the formalization the normalized factors are $1-x_i W$, so the $x_i$ are the reciprocal roots. The proof includes powers exceeding the degree. The determinant estimates, polynomial factorizations, height lemma and passage to the limit are written arguments.

[Exact controls](../scripts/power_progressions.py) check 81,842 order comparisons including 26,451 excluded positions, 7,920 determinant weight sums, 595 finite-field norms, 24,665 Newton identities and 6,007 forced zero traces. The tests compute power sums independently as traces of companion matrix powers. For $F(Y,Z)=(YZ+1)(Z+Y+2)$ they also check 27,153 resultant divisibilities from 1,138 examples with nontrivial power divisors. These examples test the identities independently of the size threshold.

[Note 100](100-square-divisors-in-short-progressions.md) gives the separate square-divisor proof with its explicit boundary comparison, rational and Gaussian column checks, and the benchmark interpretation.
