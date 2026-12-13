# Digits of projections of Gaussian divisors

**Abstract.** Let $U=13\cdot29^b$ and let $\alpha$ be a Gaussian integer with $\alpha^h\mid U+i$, where $h\ge2$ is fixed. If $|\alpha|^h\ge U^{1/2+\epsilon}$, every nonzero fixed integral linear form in its two coordinates has signed digit count tending to infinity in every fixed base. We prove a stronger exclusion for quotients of sums of units with moving coefficients. It holds for a class of binary forms at coprime inputs supported on any fixed finite set of primes. We allow factors already present in the form or introduced by substituting powers. The proof combines the Subspace Theorem with a bound on the exponents in an algebraic relation. Two local divisibilities then force the defining equation onto a fixed curve, where Siegel's theorem gives the contradiction.

## 1. Statement

Let $F\in\mathbf Z[i][T]$ be squarefree over $\mathbf Q(i)$ of degree $e\ge1$, with nonzero constant term and coprime to its coefficient conjugate $\bar F$ over $\mathbf Q(i)$. Fix a finite set $S$ of places of $\mathbf Q(i)$ including the complex place. An $S$-unit is a nonzero Gaussian rational with absolute value 1 outside $S$. Take coprime positive integers $M_0,N_0$ which are $S$-units and write
$$
  U=M_0/N_0,\quad B=N_0^e F(U),\quad C=\bar B,\quad
      H_0=\max(M_0,N_0),\quad u=e\log H_0 .
$$
We work along sequences with $H_0\to\infty$. We have $|B|\asymp H_0^e$, since the homogeneous form has no zero on the compact set of nonnegative inputs with maximum 1. Also $(B,C)$ divides a fixed nonzero Gaussian integer. Indeed a polynomial Bézout identity after clearing denominators gives divisibility into a fixed constant times a power of $N_0$, and the reversed polynomials give the same with $M_0$.

Use the logarithmic height $h_0(x)=\log\max(|a|,|d|)$ for $x=a/d\in\mathbf Q(i)$ in lowest Gaussian terms. Call a sequence **sparse** if on its index set it can be written
$$
           \frac{\sum_{j=1}^J a_j x_j}{\sum_{j=1}^J c_j z_j},
       \qquad h_0(x_j)+h_0(z_j)=O(u),\qquad
                  h_0(a_j)+h_0(c_j)=o(u),                       \tag{1}
$$
where $J$ is fixed, the $x_j,z_j$ are $S$-units, the denominator is nonzero and the coefficients belong to $\mathbf Q(i)$. They can vary with the inputs. Zero terms are allowed.

**Theorem 1.** Fix a rational $0<\tau<1$ and a real $\epsilon>0$. Suppose
$$
 \begin{split}
   &\alpha=a+ic\in\mathbf Z[i]\setminus\{0\},\qquad
     v_{\mathfrak p}(\alpha)\le\tau v_{\mathfrak p}(B)
                     \quad\text{for all Gaussian primes }\mathfrak p,\\
   &|\alpha|\ge H_0^{e(\tau/2+\epsilon)}.
 \end{split}                                                     \tag{2}
$$
Let $\gamma=\ell+ir\ne0$ be Gaussian integral with $\log|\gamma|=o(u)$. On no infinite sequence satisfying (2) is
$$
                      \ell a+rc=\tfrac12(\bar\gamma\alpha+
                                                   \gamma\bar\alpha)
$$
sparse. The quotient $a/c$, when defined, is also excluded, even if the lower bound on $|\alpha|$ is replaced by $H_0^{e\epsilon}$.

For $\tau=1/h$, the prime inequalities in (2) mean $\alpha^h\mid B$. The conclusion on linear forms permits rational $\ell,r$ of heights $o(u)$ by clearing denominators. In particular for integral forms the numbers of ordinary nonzero digits of the absolute value in any fixed base $g\ge2$ and of nonzero balanced digits in any fixed odd base both tend to infinity. Include in $S$ the primes dividing that base. Indeed the lengths of those expansions are $O(u)$ since $|\alpha|\le |B|^\tau$. For balanced digits in $[-(g-1)/2,(g-1)/2]$, a leading digit at position $n$ gives absolute value at least $g^n/2$. Also the number of powers in a shortest representation with signs must tend to infinity. With a fixed number of signed powers, delete vanishing subsums, pass to a subsequence and group successive exponents whose gaps stay fixed. All other gaps may be taken to diverge. For a nonzero value the last group, a fixed nonzero multiple of a power of $g$, dominates. Nonvanishing for all sufficiently late inputs follows from the theorem itself, since zero is sparse. Thus its greatest exponent is $O(u)$.

**Prime squares.** Take $F(T)=T+i,\ N_0=1,\ M_0=13q^b,\ q=29$. For an odd prime $p$ with $p^2\mid U^2+1$, we have $p\equiv1\bmod4$. Since $(U+i,U-i)\mid2i$, one Gaussian prime $\alpha$ of norm $p$ satisfies $\alpha^2\mid U+i$. Every sequence with $p\ge q^{(1/2+\eta)b}$ for fixed $\eta>0$ satisfies (2) for $\tau=1/2$ and $\epsilon=\eta/3$ for sufficiently large $b$. In particular all four expressions $a,c,a+c,a-c$ are covered separately at the threshold $p^4\ge q^{3b}$. There is no restriction on the other prime factors of $U^2+1$.

The theorem is ineffective. For fixed numbers of terms and fixed bounds on the ratios of the unit heights to $u$, it also excludes coefficient heights and $\log|\gamma|$ bounded by a sufficiently small positive constant times $u$ for large $H_0$. Otherwise choose a sequence with this constant tending to zero. This permits small blocks of adjacent digits in the numerator and denominator of (1). The theorem leaves open prime squares with unrestricted projections.

## 2. Variables and weights

Assume a sequence contradicts the theorem and take subsequences throughout. Write
$$
                            \log|\alpha|/u\longrightarrow s ,
                           \qquad 0<s\le\tau .
$$
For the linear form assertion $s>\tau/2$. Enlarge $S$ to be stable under conjugation. Use absolute values normalized for the product formula. Thus the complex absolute value is the ordinary modulus and the finite absolute values are $|z|_v=(\mathrm N\mathfrak p)^{-v_{\mathfrak p}(z)/2}$.

For all the units in (1), their conjugates and the inputs $M_0,N_0$, take the simultaneous limits
$$
             \theta(x)=\lim_{H_0\to\infty}(\log |x|_v/u)_{v\in S}.
$$
Each limit vector has sum zero. A product with fixed integral exponents whose limiting vector is zero has height $o(u)$, by summing the positive parts of the logs. The group generated by these vectors is free abelian of finite rank. The sum of the positive parts of $\theta(U)$ is $1/e$, by coprimality. Choose a basis starting with $1/k$ times $\theta(U)$, with $k$ a positive integer, using the primitive direction of this vector. Lift the basis to $S$-unit sequences $X_1,\ldots,X_n$. For the first vector one can take a positive rational unit $Z=X_1$ such that
$$
                         U=\lambda Z^k,\qquad
                   \lambda\in\mathbf Q_{>0}\ \text{fixed}.
$$
Indeed pass to fixed residue classes modulo $k$ of the exponents of all rational primes in $U$, then divide out their fixed representatives. For each other basis element take a product of the given units. Every original unit is a Laurent monomial in the $X_i$ times an element of height $o(u)$. The same statement holds for every $\bar X_i$, since conjugation preserves the group of limit vectors.

Let $E$ be generated over $\mathbf Q(i)$ by the small factors in these descriptions, the coefficients from (1), $\gamma$ and their conjugates. By diagonal extraction stabilize every polynomial equality over $\mathbf Q(i)$ involving these generators and $X_i,\alpha,\bar\alpha$. That is, each polynomial is either eventually zero or eventually nonzero. Taking sequences modulo eventual equality gives a domain, and every nonzero denominator is invertible as a sequence. Thus $E$ is a field of sequences, all of height $o(u)$, and $\mathbf Q(i)$ is relatively algebraically closed in $E$. Indeed any element algebraic over $\mathbf Q(i)$ takes only finitely many values there, and one equality must persist.

Put
$$
 R=E[X_1^{\pm1},\ldots,X_n^{\pm1}],\quad K=\operatorname{Frac} R.
$$
Both $R$ and $K$ are stable under conjugation. We show in §3 that the $X_i$ are algebraically independent over $E$. For each Laurent monomial $\mathbf X^\nu$, let $\theta_v(\nu)$ be its limiting log absolute value at $v$ divided by $u$. For a nonzero Laurent polynomial $f$, put
$$
         h_v(f)=\max_{\nu\in\operatorname{supp} f}\theta_v(\nu),
                   \qquad w(f)=\sum_{v\in S} h_v(f).             \tag{3}
$$
These are formal support bounds, allowing ties at any individual place. The functions are additive on products, since for each weight the parts of maximal weight multiply without total cancellation. The width $w$ is nonnegative, vanishing exactly on monomials times elements of $E^\times$. Indeed each weight vector has sum zero and the vectors of distinct monomials are distinct. For $Z$, the sum of the positive weights is $1/(ek)$. Hence a polynomial in $Z$ of degree $l$ with nonzero constant term has width $l/(ek)$. We have $h_\infty(B)=h_\infty(C)=1$ and $h_v(B)=h_v(C)=0$ at each finite place, since $M_0,N_0$ are coprime, $F$ has nonzero endpoints and the powers of $U$ are distinct monomials up to scalars. In particular $w(B)=w(C)=1$.

## 3. A dimension inequality

We record how we use the [Subspace Theorem, Bilu, Theorem 2.5](https://numdam.org/item/AST_2008__317__1_0.pdf#page=7). Write $\mathcal O_S$ for the ring of $S$-integers. All elements below are in the stabilized field of sequences. Let $V$ be a space of dimension $N\ge1$ over $E$ of elements of height $O(u)$. Suppose that one basis evaluates into $Q_*\mathcal O_S$ after common clearing of log size $o(u)$, where $Q_*\in\mathbf Z[i]$ is supported outside $S$ and $\log|Q_*|=(g+o(1))u$. This divisibility then holds with the same allowance on any fixed finite list in $V$. For each $v\in S$ take any basis $F_{v,1},\ldots,F_{v,N}$ of $V$ over $E$, with
$$
             \log|F_{v,j}|_v\le (h_{v,j}+o(1))u.
$$
**Lemma 2.** Under these assumptions
$$
                          Ng\le\sum_{v\in S}\sum_{j=1}^N h_{v,j}.  \tag{4}
$$
**Proof.** Express all the local bases in the original basis. Let $E_l$ be the $\mathbf Q(i)$-span in $E$ of all products of at most $l$ of the matrix entries, including 1. Its dimension $r_l$ grows at most polynomially since there are finitely many entries. For arbitrarily small $\delta>0$ choose a fixed $l$ with $r_{l+1}\le(1+\delta)r_l$. Multiply each original basis element by every member of a basis of $E_{l+1}$. The $N r_{l+1}$ resulting sequences are independent over $\mathbf Q(i)$.

At $v$, products of the local basis with a basis of $E_l$ are $N r_l$ independent fixed $\mathbf Q(i)$-linear forms on these coordinates. Their weights are bounded as before since the added factors have height $o(u)$. Complete them to a basis of forms by at most $N\delta r_l$ coordinate projections. Their upper weights are bounded by a constant independent of $l$, using the original height bounds. Clear all small denominators on the coordinate vector and divide it by $Q_*$. It is now $S$-integral, has logarithmic projective height $O_l(u)$, and the sum of its local log bounds has decreased by $(g+o(1))u$ per coordinate.

If (4) failed, a small enough fixed $\delta$ would make the product of the absolute values of all forms at their respective places less than $\exp(-c u)$ for some $c>0$. By the cited theorem the vectors belong to finitely many proper linear subspaces. In dimension one the product formula suffices. A fixed dependence on an infinite subsequence contradicts independence by stabilization of equalities. This proves (4).

**Independence and bad primes.** If distinct Laurent monomials have a relation over $E$, take one with minimal support. At each place all but one term give a basis of the span, and we may omit a term of largest weight there. In (4) the full monomial weights sum to zero, and the omitted weights sum to a strictly positive width by (3). This contradicts (4) with $g=0$. Thus the $X_i$ are algebraically independent.

In $R$, the elements $B,C$ are units times $F(\lambda Z^k),\bar F(\lambda Z^k)$. These two polynomials are coprime and squarefree, since their roots are nonzero and the substitution is unramified there. Write $G_i$ for the distinct monic irreducible factors of the first over $\mathbf Q(i)$, and $\bar G_i$ for their coefficient conjugates. They remain irreducible over $E$ since any monic factor has algebraic coefficients, and hence also in $R$. Put
$$
             \omega_i=w(G_i)=w(\bar G_i)=\deg(G_i)/(ek),
                                    \qquad \sum_i\omega_i=1 .
$$
For each finite $v\in S$, $\log|B|_v,\log|C|_v=o(u)$. Indeed suppose one, say the first, had a strictly negative proportional bound on a subsequence. Use (4) on the space with basis $M_0^j N_0^{e-j}$ for the occupied indices of $F$. These elements are independent and their weights sum to zero over the places. At $v$ replace an endpoint of weight zero by $B$, keeping a basis since the endpoint coefficient is nonzero. This saves a positive weight, contradicting (4) with $g=0$. The other case is identical.

## 4. The coefficients of a minimal polynomial

**Lemma 3.** Suppose $y\ne0$ is a Gaussian integer sequence with $\log|y|=(t+o(1))u$, included in the stabilization, and algebraic of degree $D$ over $K$. Put $t_\infty=t$ and $t_v=0$ for finite $v\in S$. Its monic minimal polynomial is
$$
                 P(Y)=\sum_{j=0}^D P_j Y^j,\qquad P_j\in R,
$$
and every nonzero $P_j$ satisfies $h_v(P_j)\le(D-j)t_v$ for all $v\in S$.

**Proof.** Start with a primitive relation $P\in R[Y]$ of degree $D$, before monic normalization. Put
$$
            W=\sum_{v\in S}\max_{P_j\ne0}\{h_v(P_j)+jt_v\}.
$$
We prove $W\le Dt$. In particular $Dt+w(P_D)\le Dt$ so the leading coefficient has width zero and is a single monomial times an element of $E^\times$. The leading term realizes the maximum at every place. Division by that unit gives the result.

For positive integers $M,J$, $J\ge D$, take all monomials $\mathbf X^\nu y^j$ in the box
$$
                  0\le\nu_i\le M\quad(1\le i\le n),
                   \qquad 0\le j\le J.
$$
Write $\mathcal A$ for the index set, and $\mathcal A'$ for the set of indices of Laurent monomials $\mathbf X^\nu Y^j$, with $j\ge0$, whose product with $P$ is supported in the box. All relations on the box have basis
$$
                   \mathbf X^\nu Y^j P,\qquad (\nu,j)\in\mathcal A'.
$$
Indeed the relation ideal in $R[Y]$ is generated by $P$ by Gauss's lemma. Each upper or lower exponent bound in the box is for a linear functional, whose extremum on a product is the sum of the extrema. The two extremal polynomials multiply without total cancellation. Thus every multiplier of a relation supported in the box uses only indices in $\mathcal A'$, and the displayed shifts are independent.

Apply Lemma 2 with $g=0$ to the span of the evaluated monomials. At place $v$ their upper weights are $\theta_v(\nu)+jt_v$ by integrality at the finite places. At each place separately, delete from the box the largest monomial of each shifted relation for that upper weight, breaking ties by lexicographic order. These leading terms are distinct because the order is translation invariant. Triangular elimination gives a basis on the remaining columns. Summed over all places in $S$, the deleted weights for the shift $(\nu,j)$ contribute $jt+W$. Thus (4) gives
$$
           0\le \sum_{(\nu,j)\in\mathcal A} jt
                   -\sum_{(\nu,j)\in\mathcal A'}(jt+W).
$$
For each $j$ between 0 and $J$, the number of box indices is $(M+1)^n$. In $\mathcal A'$ the possible $j$ run from 0 to $J-D$ for large $M$, since $P_0\ne0$. Each interval for $\nu_i$ has lost a fixed number of positions. Thus at each allowed $j$ the count divided by $(M+1)^n$ tends to 1 in both sets. Taking the limit as $M\to\infty$ for fixed $J$ gives
$$
                 0\le t\sum_{j=J-D+1}^J j-(J-D+1)W .
$$
Divide by $J$ and let $J\to\infty$. This proves the claimed bound.

**A consequence for ratios.** Write $\tau=m/h$ with $1\le m<h$. Then $\beta=B^m/\alpha^h$ is Gaussian integral. If $a/c\in K$, then $y=\alpha/\bar\alpha\in K$. Both $B^m y^{-h}$ and $C^m y^h$ are integral sequences of log size $mu+O(1)$, hence Laurent polynomials by Lemma 3. Since $B,C$ are squarefree in $R$, at every irreducible of $R$ the order of $y$ therefore lies between $-m/h$ and $m/h$. It is zero. Thus $y$ is a monomial times a member of $E$. As $|y|=1$ and all its finite log absolute values in $S$ are $o(u)$ by §3 and (2), its weight vector is zero and $y\in E$. But $(\alpha,\bar\alpha)\mid(B,C)$, since $\alpha\mid B$ and $\bar\alpha\mid C$ numerically, so this gcd has bounded norm. Hence $h_0(y)=su+o(u)$, a contradiction. This proves the quotient assertion. In particular the linear form of Theorem 1 is eventually nonzero, including when one coefficient vanishes, since $a,c\ne0$ eventually by the same gcd bound.

## 5. From a sparse projection to an algebraic relation

Suppose now that $d=\alpha+\gamma\bar\alpha/\bar\gamma\in K$. This follows from a sparse linear form as in Theorem 1. We first show that $\alpha$ is algebraic over $K$. Write $Z=X_1,\ \mathbf T=(X_2,\ldots,X_n)$. Pass to a subsequence so that $\log|\bar\gamma d|/u$ has a limit. Lemma 3 applied in degree one to $\bar\gamma d$ gives $d\in R$.

Suppose that $\alpha$ is transcendental. Take the independent monomials
$$
            Z^a\mathbf T^\nu \alpha^j,\quad
      0\le a\le M,\quad 0\le\nu_i\le H,\quad 0\le j<D.
$$
Use $Y$ for the variable replacing $\alpha$. For a positive integer $J$, impose divisibility of the coefficient of $Y^j$ by $B^{e_j}$, and of the coefficient of $(Y-d)^j$ in the expansion about $d$ by $C^{e_j}$, where
$$
                            e_j=\lceil \tau (J-j)_+\rceil .
$$
A polynomial in this subspace takes values divisible by both $\alpha^J$ and $\bar\alpha^J$ outside $S$, after a small clearing. Indeed $v_{\mathfrak p}(B^{e_j})\ge(J-j)v_{\mathfrak p}(\alpha)$ for $j<J$ by (2). For the second condition use $\alpha-d=-\gamma\bar\alpha/\bar\gamma$. Taking the product of the two divisors costs at most a fixed factor from the gcd, and their parts supported in $S$ have log size $o(u)$ by §3.

The codimension over $E$ is at most
$$
                         2ek\sum_{j=0}^{D-1} e_j
                                    (H+O_{D,J}(1))^{n-1}.
$$
Indeed reduce in $Z$ modulo the indicated powers, of degrees $ek e_j$ after removing units, then compare coefficients of the powers of $\mathbf T$. The inverse of $Z$ exists in each nontrivial quotient. Each power of $d$ used is bounded in degree independently of $M,H$, and the moduli involve only $Z$. This also justifies the common small clearing on any fixed basis, since all divisions in $Z$ use coefficients of $E$.

At each place order the full monomial basis by decreasing upper weight as in Lemma 3. Row-reduce a basis of the constrained space over $E$ in that order. Each row has upper weight at most that of its pivot monomial, since coefficients have height $o(u)$. Summing the upper weights of all monomials over the places costs $(M+1)(H+1)^{n-1}s D(D-1)/2$. Each omitted position per place increases the sum by at most $M/(ek)+O(H+1)$ in total. Indeed the powers of $Z$ lose at most $M\max(0,-\theta_v(Z))$ at place $v$, and the sum of these bounds is $M/(ek)$. All remaining weights are bounded below by $-O(H+1)$. Applying (4) with $g=2Js$, dividing by $(M+1)(H+1)^{n-1}$, then letting $M\to\infty$ followed by $H\to\infty$, gives
$$
             2DJs\le s D(D-1)/2+2\sum_{j=0}^{D-1}e_j .
$$
Take $J=\lfloor Ds/\tau\rfloor\le D$. The doubled sum is at most $\tau J(J+1)+2J$. Divide by $D^2$ and let $D\to\infty$. We get $2s^2/\tau\le s/2+s^2/\tau$, contrary to $s>\tau/2$.

## 6. The shape of the minimal polynomial

Now write $D=[K(\alpha):K]$, and use $P$ for the monic minimal polynomial of $\alpha$. Its coefficients satisfy Lemma 3 with $t=s$. Denote the field norm to $K$ by $\mathcal N$. Since $\beta=B^m/\alpha^h$ is integral as a sequence and $\log|\beta|=(m-hs+o(1))u$, Lemma 3 also applies to $\beta$. Its norm from $K(\alpha)$ is a power of its norm from $K(\beta)$. We have
$$
       B^{mD}=\mathcal N(\alpha)^h\mathcal N(\beta),\qquad
       w(\mathcal N(\alpha))\le Ds,\quad
       w(\mathcal N(\beta))\le D(m-hs).
$$
Both norms are Laurent polynomials. By additivity of width the bounds must be equalities. Here and below write $r=Ds$, using $\gamma$ for the coefficients of the linear form. The norm identity and unique factorization give
$$
 P_0=\kappa L G(Z),\qquad G=\prod_i G_i^{r_i},\qquad
       \sum_i\omega_i r_i=r,\qquad \kappa\in E^\times ,
$$
where the $r_i$ are nonnegative integers and $L$ is a Laurent monomial. Unlike the $r_i$, the number $r$ need not be integral. Write $s_\infty=s,\ s_v=0$ at finite places and $\sigma_v=\theta_v(L)$. We have $h_v(P_0)=Ds_v$ at every place, since these upper bounds sum to the width. Therefore
$$
          \sigma_v=Ds_v-\deg(G)\max(0,\theta_v(Z)).
$$
As $Z$ is rational the vector $(\sigma_v)_v$ is invariant under conjugation, and $\bar L/L\in E^\times$.

For each prime $G_i$, fix an extension of its valuation to a splitting field. Every root $y$ of $P$ has valuation $a_y$ between 0 and $\tau$. Indeed $y$ and $B^m/y^h$ are integral over $R$ by Lemma 3 and conjugacy over $K$, and each $G_i$ occurs just once in $B$. We have $\sum_y a_y=r_i$. Comparing elementary symmetric functions gives
$$
              \operatorname{ord}_{G_i} P_j\ge\max(0,r_i-\tau j).
                                                                  \tag{5}
$$
In particular $G\mid P_1$ since $\tau<1$. Its width is at most $r-s$ if nonzero, while $w(G)=r$. Therefore $P'(0)=0$.

Complex conjugation preserves $R$ and gives $\bar\alpha=(\bar\gamma/\gamma)(d-\alpha)$. By minimality,
$$
                 P(Y)=(-\gamma/\bar\gamma)^D
                                  \bar P((\bar\gamma/\gamma)(d-Y)).
$$
In particular $P'(d)=0$ and $P(d)=\kappa' L\bar G(Z)$ with $\kappa'\in E^\times$. Since $P'(0)=0$, we have the following divisibility in $R$.
$$
                     d^2\mid \kappa'\bar G(Z)-\kappa G(Z) .       \tag{6}
$$
The right hand side is nonzero since $G,\bar G$ are coprime of positive degree.

**The shift has fixed polynomial part.** There is a unit $W\in R^\times$ and a polynomial $J_0\in\mathbf Q(i)[Z]$ with nonzero constant term such that $d=WJ_0(Z)$. First remove all monomial factors and take a monic polynomial $J_0\in E[Z]$. This is possible by (6) and unique factorization, since a polynomial in $Z$ gains no new nonunit factors from adjoining other Laurent variables. If $J_0$ is nonconstant, each of its roots is a repeated root on the right of (6), and so is a zero of
$$
                            G'\bar G-G\bar G' .
$$
This polynomial is nonzero since $G/\bar G$ is nonconstant. Thus the roots of $J_0$ are algebraic over $\mathbf Q(i)$, and relative algebraic closure places its coefficients in $\mathbf Q(i)$. Write $\rho_v=\theta_v(W)$ for the limit weights of this unit, ignoring its small scalar. We have $\sum_v\rho_v=\sum_v\sigma_v=0$.

## 7. Uniqueness from two families of polynomial primes

Put $Q(Y)=P(WY)/(\kappa L)$, so $Q(0)=G$ and its leading coefficient is a unit. Consider polynomials $A\in R[Y]$ of degree at most $D$ with the following properties. Use $A_j$ for the coefficient of $Y^j$ and $A_j^*$ for the coefficient of $(Y-J_0)^j$ in the expansion about $J_0(Z)$.
$$
 \begin{split}
   &h_v(A_j)\le (D-j)s_v+j\rho_v-\sigma_v\qquad (v\in S),\\
   &\operatorname{ord}_{G_i} A_j,\quad \operatorname{ord}_{\bar G_i} A_j^*
                                \ \ge\ \max(0,r_i-\tau j)
                                          \qquad(\text{all }i).
 \end{split}                                                     \tag{7}
$$
Zero coefficients are allowed. The polynomial $Q$ satisfies (7) by Lemma 3, (5), and the conjugation identity using $WJ_0=d$. At $G_i$ its roots have valuations in $[0,\tau]$ summing to $r_i$. At $\bar G_i$ the same holds for the roots minus $J_0$.

**Lemma 4.** Every $A$ satisfying (7) is an $E$-multiple of $Q$.

**Proof.** Suppose a nonzero such $A$ has degree $d'$. If its resultant with $Q$ in $Y$ is nonzero, its width is at most $Dr$. In fact a Sylvester term selects $d'$ coefficients of $Q$ and $D$ of $A$, with total index sum $Dd'$. This follows by subtracting the row shifts $0,\ldots,d'-1$ and $0,\ldots,D-1$ from the sum of column indices $0,\ldots,D+d'-1$. At place $v$ the resulting weight is bounded above by
$$
           (D+d')(D s_v-\sigma_v)-Dd'(s_v-\rho_v).
$$
Summing over $v$ gives the bound $D^2s=Dr$.

For each root $y$ of $Q$ with $G_i$-valuation $a\in[0,\tau]$, (7) gives
$$
    \operatorname{ord}_{G_i} A(y)
       \ge\min_{0\le j\le d'}\{\max(0,r_i-\tau j)+ja\}
       \ge r_i a/\tau .
$$
The last comparison follows on either side of $j=r_i/\tau$. Since the leading coefficient of $Q$ is a unit, the root formula for the resultant gives order at least $r_i^2/\tau$ at $G_i$. Using $Y-J_0$ gives the same order at $\bar G_i$. Additivity of width and Cauchy–Schwarz now give
$$
                Dr\ge (2/\tau)\sum_i\omega_i r_i^2
                                    \ge 2r^2/\tau ,
$$
contradicting $s=r/D>\tau/2$.

Thus the resultant is zero, and irreducibility over $K$ gives $A=cQ$ with $c\in K$. The leading coefficient of $Q$ is a monomial times a scalar with weight vector $(D\rho_v-\sigma_v)_v$. Every monomial of the leading coefficient of $A$ has that same vector by (7) and the zero sum of its weights. Thus $c\in E$, as claimed.

## 8. Descent to one fixed curve

Keep from $Q$ only the monomials with zero exponent of every variable $X_i$ for $i\ge2$. This projection preserves (7). Indeed it commutes with expansion about $J_0(Z)$ and with multiplication by $G_i,\bar G_i$, so also preserves the required divisibilities. The constant term in $Y$ is still $G$. Lemma 4 forces the projection to equal $Q$.

Thus $Q\in E[Z^{\pm1},Y]$. Conditions (7) together with $Q(0)=G$, where 0 means $Y=0$, now form a finite affine linear system over $\mathbf Q(i)$. In fact $\theta_v(Z)$ takes both positive and negative values, so for each $Y$-degree only finitely many powers of $Z$ are permitted. Test the divisibilities by ordinary polynomial remainders after clearing negative powers of $Z$. This does not affect the orders since all $G_i,\bar G_i$ have nonzero constant term. Lemma 4 gives a unique solution, so all coefficients belong to $\mathbf Q(i)$. The leading coefficient in $Y$ is $c Z^l$ for $c\in\mathbf Q(i)^\times,\ l\in\mathbf Z$.

The affine curve
$$
                        Q(Z,Y)=0,\qquad Z V=1
$$
is irreducible over $\mathbf Q(i)$. This follows from irreducibility over $K$ in $Y$ and the unit leading coefficient in $\mathbf Q(i)[Z^{\pm1}]$. It has infinitely many rational points over this field, given by the evaluations $Z=(U/\lambda)^{1/k},\ Y=\alpha/W,\ V=1/Z$. Indeed $Z$ is a positive rational of unbounded height by construction. The curve is therefore geometrically irreducible, since distinct conjugate components would intersect in only finitely many points. These points are integral outside one fixed finite set of places. Indeed enlarge $S$ by all coefficient denominators and the divisors of $c$. The leading coefficient is then a unit and the monic equation proves integrality of $Y$.

By [Siegel's theorem in the form of Alvanos, Bilu and Poulakis, Theorem 1.1](https://arxiv.org/pdf/0907.2097#page=2), the smooth projective model has genus zero and at most two geometric points at infinity. These must include all zeros and poles of $Z$ because both $Z,V$ are affine coordinates. Over the algebraic closure, choose a rational parameter with that one zero and one pole at 0 and infinity. Then $Z$ is a constant times a positive power of the parameter, hence is unramified over every finite nonzero value.

Choose $i$ with $r_i>0$ and a root $z\ne0$ of $G_i$. Then $Q(z,0)=0$, so there is a point over $Z=z$ with $Y=0$ on the normalization. At that point $Z-z$ has order one and $Y$ has order at least one. The constant term $G$ has order exactly $r_i$ since $G_i$ has simple roots disjoint from the other factors. Every term $Q_j Y^j$ for $j>0$ has order at least $r_i-\tau j+j>r_i$ by (7). Cancellation is impossible. This proves Theorem 1.

## 9. Verification and scope

[GaussianProjections.lean](../lean/GaussianProjections.lean) checks the finite comparisons giving the box bound and algebraicity, the repeated-factor implication in (6), the weight sum for a Sylvester term given its index sum, the root-order comparison, the weighted combination of the factors, and the final order contradiction. The field constructions, dimension estimates, resultant argument and use of Siegel's theorem are written proofs.

[gaussian_projections.py](../scripts/gaussian_projections.py) tests the box contradiction, 400 weighted order profiles, and finite linear systems from the proof. To describe the systems, specialize to $F(T)=T+i,\ N_0=1,\ M_0=13q^b,\ q=29$ with the units in (1) powers of $q$. In this case $B=13q^{b_0}Z^k+i$, taking $b_0=b\bmod k$. Its reciprocal is Eisenstein at $3+2i$, so there is one prime on each side. The right side in (6) is squarefree in the Laurent ring. Indeed $C/B$ is fractional linear in $U$, its $r$-th power is unramified over every finite nonzero target value, and $U$ is a monomial in $Z$. Thus take $L=1,\ W=d,\ J_0=1$, absorbing scalar units in $\kappa,\kappa'$. Uniqueness now permits projection directly onto powers of $U$. Write $U=iV$ and $h=D\rho_\infty$, an integer in $[0,r]$ by the leading coefficient. The permitted monomials $Y^j V^l$ satisfy
$$
                  jh\le Dl\le Dr-j(r-h).
$$
The two order constraints say that the Taylor coefficients at $(Y,V)=(0,-1),(1,1)$ of indices $(j,n)$ vanish for $n+\tau j<r$.

For $\tau=1/2,\ 1\le D\le24,\ D/4<r\le D/2$, the script checks 567 systems. Of these, 509 have only the zero solution, 39 have just a one-dimensional space of solutions of lower degree, and 19 have a one-dimensional solution space with a term of degree $D$ in $Y$. Each nonzero space is generated by a positive integral power of one of three polynomials.
$$
 \begin{split}
 &1+V+V^h(4Y^3-6Y^2),\qquad h=0,1,\\
 &(1+V)^2+V(80Y^7-280Y^6+336Y^5-140Y^4).
 \end{split}
$$
Modular elimination gives a lower bound for each rank. Exact integer substitution of the claimed generators gives the matching upper bound in all 58 cases with a kernel. The other five values of $\tau$ tested are exploratory modular checks. The nonzero polynomials illustrate why a final argument on integral points is useful. Their existence gives no infinite family of numerical solutions.
