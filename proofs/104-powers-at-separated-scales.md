# Perfect powers on a grid of powers of one integer

**Abstract.** Fix an integer base $q\ge2$ and a power $k\ge2$. For any rational Laurent polynomial $F$, the integer vectors $\mathbf n$ for which $F(q^{n_1},\ldots,q^{n_r})$ is a rational $k$-th power form a finite union of cosets of subgroups of $\mathbf Z^r$. On each coset there is a Laurent polynomial identity giving the root. We prove this by a weighted resultant estimate and interpolation in a thin interval of weights. The proof allows several distinct orders of magnitude among the exponents. Applications include a bound on the signed digit count of a root, a four-digit finiteness statement over number fields, and a divisibility condition on sparse representatives of the squareclass of $1+169\cdot29^{2b}$. The finiteness statements are ineffective.

## 1. Statements

Put $q^{\mathbf n}=(q^{n_1},\ldots,q^{n_r})$. A coset in $\mathbf Z^r$ may have any rank, including zero. We count zero as a $k$-th power. For $z\ne0$, write $[z]$ for its class in $\mathbf Q^\times/\mathbf Q^{\times k}$.

**Theorem A.** For $F\in\mathbf Q[X_1^{\pm1},\ldots,X_r^{\pm1}]$ and a finite subgroup $\Gamma\subseteq\mathbf Q^\times/\mathbf Q^{\times k}$, the set
$$
   \left\{\mathbf n\in\mathbf Z^r:
    F(q^{\mathbf n})=0\ \text{or}\ [F(q^{\mathbf n})]\in\Gamma\right\}
$$
is a finite union of cosets. Each can be written $\mathbf n=\mathbf c+M\mathbf u$, with $\mathbf u\in\mathbf Z^s$ and $M$ an integral matrix of column rank $s$, so that
$$
           F(q^{\mathbf c}\mathbf T^M)=\gamma A(\mathbf T)^k
$$
for a rational Laurent polynomial $A$ and a representative $\gamma$ of an element of $\Gamma$. The $i$-th input on the left is $q^{c_i}\prod_j T_j^{M_{ij}}$. In particular one may take $\gamma=1$ throughout for the exact power problem.

For an integer $m$, let $w_q(m)$ be the least number of terms in a representation as a sum of signed powers $\pm q^j$, with $j\ge0$. Repetitions are permitted and $w_q(0)=0$. This differs from counting nonzero digits in the ordinary expansion.

**Theorem B.** The following consequences hold.

1. For fixed $q,k,L$, the integers $y$ satisfying $w_q(y^k)\le L$ have bounded $w_q(y)$.
2. Fix a number field $K$ and $k\ge2$. Only finitely many odd positive integers with exactly four nonzero binary digits are $k$-th powers in $K$.
3. Put $F_b=1+169\cdot29^{2b}$. For each fixed $L$ and all sufficiently large $b$, every integer $H$ with $w_{29}(H)\le L$ satisfies
$$
                     F_b H\ \text{a square}\quad\Longrightarrow\quad F_b\mid H .
$$
In particular the minimum signed digit count of $F_b/g^2$, over all $g>1$ with $g^2\mid F_b$, tends to infinity, with the minimum of the empty set interpreted as infinity.

The third statement imposes no conditions on the prime factors of $g$ or the remaining cofactor. For $F_b=D_b Y_b^2$ with $D_b$ squarefree, a bounded signed digit count for $D_b C^2$ forces $Y_b\mid C$ eventually. We obtain no rate of growth and no finiteness result for rows with unrestricted cofactors.

**Related work.** Corvaja and Zannier proved finiteness for odd perfect powers with four nonzero binary digits. Their [Remark 1.4(ii)](https://www.numdam.org/item/AIF_2013__63_2_715_0.pdf#page=4) asks about a fixed exponent and a fixed number field. Theorem B(2) addresses that question. Their result over the integers also treats variation of the exponent. Our $k$ is fixed. For further background see [Moscariello, pp. 1–2](https://arxiv.org/pdf/2101.10415#page=1) on polynomial families and [Darsana, Nair and Rout, Theorem 1.1](https://arxiv.org/pdf/2610.08310#page=3) on four terms with coefficients. We make no priority claim.

We give a second formulation for variable polynomials. For a rational polynomial $P$ in any finite number of variables with constant term one, write $H(P)$ for the largest absolute coefficient after clearing denominators primitively. The positive denominator is one of those coefficients.

**Theorem C.** Fix $r,d\ge1$ and $\Gamma$ as above. There are $\epsilon>0$ and $B_0$ such that the following holds for all integers $b_i\ge B_0$ and $P_i\in\mathbf Q[X]$ satisfying
$$
 P_i(0)=1,\qquad \deg P_i\le d,\qquad H(P_i)\le q^{\epsilon b_i}
                       \qquad(1\le i\le r).
$$
Put $V=\prod_i P_i(q^{-b_i})$. Then $V>0$, and $[V]\in\Gamma$ if and only if for some integers $1\le m_i\le (rd)^{r-1}$ one has
$$
                  \prod_i P_i(q^{-b_i}T^{m_i})=A(T)^k,
           \qquad A\in\mathbf Q[T],\qquad A(0)=1 .
$$
In particular $[V]\in\Gamma$ implies $V$ is an exact rational $k$-th power. The substitution bound is explicit. No bound on a ratio $b_i/b_j$ is assumed.

**Corollary D.** Take positive rationals $t_i$ of logarithmic height $o(b_i)$, with $\min b_i\to\infty$, and write $\lambda_i=t_i q^{-b_i}$. For either fixed sign throughout, pairwise distinct $\lambda_i$ give independent classes of $1\pm\lambda_i$ modulo $\Gamma$ for every sufficiently late tuple of fixed length. Independence means that the exponents in any relation are zero modulo $k$. For mixed signs, rewrite every plus term as $(1-\lambda_i^2)/(1-\lambda_i)$. The resulting product has class in $\Gamma$ exactly when the total exponent at every distinct argument of a minus term is zero modulo $k$.

In particular, for every fixed $r$, any $r$ distinct sufficiently late $F_b$ are independent modulo squares and any fixed finite subgroup of squareclasses. The same holds for the cofactors obtained by dividing the rows by arbitrary integer squares.

**Proof strategy.** Sections 2 and 3 supply the interpolation lemma. Sections 4 through 6 use it to force a polynomial identity separately at each scale. The main device is a degree parameter much larger than the largest exponent. This makes the denominator of the numerical root negligible on that scale. Section 7 proves Theorem C and Corollary D. Section 8 applies the same argument to ratios of successive partial sums to prove Theorem A. Sections 9 through 11 give the applications in Theorem B.

## 2. Weighted orders and a resultant

Use complex coefficients or any algebraically closed field of characteristic zero. Given positive weights $\omega_i$, put
$$
 \nu_\omega(F)=\min_{\mathbf a}
   \{\omega\cdot\mathbf a : [\mathbf x^{\mathbf a}]F(\mathbf1+\mathbf x)\ne0\},
 \qquad
 w_\omega(F)=\operatorname{diam}\{\omega\cdot\mathbf a :
                                    [\mathbf X^{\mathbf a}]F\ne0\}.
$$
These are the order at $\mathbf1$ and the width of the monomial support. Both are additive on products. Indeed lowest-weight terms multiply without total cancellation, and so do highest-weight terms for the width.

Let $f,g$ be nonzero polynomials and single out $X_i$ of weight $\lambda=\omega_i$. Put $a=\deg_i f,\ b=\deg_i g$, and let $\rho$ be the weighted order on the remaining variables. Write $c_f,c_g$ for the respective minima of $\rho$ over the nonzero coefficients when viewing the two polynomials as univariate in $X_i$. These minima are unchanged on writing the polynomials in $x=X_i-1$, by the invertible constant triangular change. If the resultant is nonzero, then
$$
 \rho(\operatorname{Res}_{X_i}(f,g))\ \ge\
 b c_f+a c_g+
       \frac{(\nu_\omega(f)-c_f)(\nu_\omega(g)-c_g)}{\lambda}. \tag{1}
$$
We take $\rho$ to be zero on nonzero constants.

For the proof put $U=\nu_\omega(f)-c_f,\ V=\nu_\omega(g)-c_g$. Thus $0\le U\le a\lambda,\ 0\le V\le b\lambda$. The coefficient of $x^q$ in $f$ has order at least $c_f+(U-\lambda q)_+$. In a nonzero term of the Sylvester determinant in ascending powers of $x$, a row for $f$ shifted by $j$ selecting column $l$ therefore has excess order $d$ above $c_f$ satisfying
$$
           d\ge (U+\lambda j-\lambda l)_+ .
$$
For $g$ interchange $U,V$ and use $c_g$. Put
$$
        P(t)=t_+^2-(t-\lambda)_+^2 .
$$
This is increasing in the weak sense and $2\lambda$-Lipschitz. Thus in the first type of row
$$
          P(U+V-\lambda l)\le P(V-\lambda j)+2\lambda d .
$$
Every column occurs exactly once. For $0\le t\le h\lambda$ one has
$\sum_{j=0}^{h-1}P(t-\lambda j)=t^2$ by telescoping. Summing the row inequalities gives
$$
             (U+V)^2\le V^2+U^2+2\lambda\sum d.
$$
Every nonzero determinant term consequently has order at least the right side of (1). Cancellation can only increase the order.

## 3. Interpolation in a thin interval

Consider a sequence of positive weight vectors of fixed dimension $p$. Suppose every fixed nonzero integer vector $\mathbf a$ satisfies
$$
         \liminf\frac{|\omega\cdot\mathbf a|}
                         {\max_{i:a_i\ne0}\omega_i}>0 .         \tag{2}
$$
This condition survives restriction to a subset of variables and common rescaling by any sequence of positive numbers.

**Lemma 1.** For nonzero polynomials of fixed variable count, allowed to change with the sequence, one has
$$
   \sum_i\omega_i\deg_i F=O(1),\quad w_\omega(F)=o(1)
                    \quad\Longrightarrow\quad \nu_\omega(F)=o(1).
                                                                    \tag{3}
$$
Here the individual weights need not tend to zero.

**Proof.** Induct on $p$. In one variable the order at 1 is at most the ordinary degree minus the least exponent, which proves (3). Suppose a sequence contradicts (3) and $\nu_\omega(F)$ is bounded below by a positive constant. For each nonconstant irreducible factor $f$, counting multiplicity, put $h_f=\sum_i\omega_i\deg_i f$. Since $\nu_\omega(f)\le h_f$, $\sum_f h_f=O(1)$, and $\sum_f w_\omega(f)=o(1)$, there is a choice of one factor along a subsequence with
$$
              \nu_\omega(f)\gg h_f,\qquad
              w_\omega(f)=o(h_f).
$$
For instance discard the factors with $\nu_\omega(f)<c h_f$ for sufficiently small fixed $c$. The rest have total $h_f$ bounded below, so minimize $w_\omega(f)/h_f$ there. Divide the weights by $h_f$. In this normalization
$$
    \sum_i\omega_i\deg_i f=1,\quad \nu_\omega(f)\gg1,\quad w_\omega(f)=o(1).
$$
Pass to a fixed set of active variables. If their weights were all bounded away from zero, all degrees would be bounded and (2) would force a monomial, contradicting positive order. Thus on a subsequence an active weight $\lambda=\omega_i$ tends to zero.

Let $g=X_i\partial_{X_i}f$. The order drops by at most $\lambda$, so $\nu_\omega(g)\gg1$. These polynomials are coprime. Otherwise the irreducible $f$ would divide $X_i$ or its own lower-degree derivative, impossible since $f$ vanishes at $\mathbf1$ and the derivative is nonzero. Put $a=\deg_i f,\ b=\deg_i g\le a$. Both coefficient minima $c_f,c_g$ in (1) are $o(1)$. Indeed every nonzero coefficient polynomial in the original $X_i$ basis has bounded weighted degrees and width $o(1)$ on the other variables, so apply the induction hypothesis to any choice of one such coefficient in each polynomial. It follows that
$$
                 \rho(H)\gg 1/\lambda,\qquad
                        H=\operatorname{Res}_{X_i}(f,g)\ne0 .
$$
On the other hand
$$
       \deg_j H\le b\deg_j f+a\deg_j g,\qquad
       w_{\omega'}(H)\le b\,w_\omega(f)+a\,w_\omega(g)
$$
where $\omega'$ omits $\omega_i$. For the second estimate, every term of the Sylvester determinant uses $b$ coefficients of $f$ and $a$ of $g$, and their eliminated-variable exponents sum to $ab$. This last identity follows by summing the selected column indices and subtracting the row shifts. Thus omitting the eliminated weights subtracts the same $\lambda ab$ from every term. The order and width must be distinguished here. This width computation uses the original powers of $X_i$.

Since $\lambda a\le1$ and $w_\omega(g)\le w_\omega(f)$, the weights $\lambda\omega'$ give $H$ bounded weighted degrees and width $o(1)$. Induction gives $\lambda\rho(H)=o(1)$, a contradiction. This proves the lemma.

**Lemma 2.** Under (2) assume also that $\max_i\omega_i\to0$. Let $m_i$ be positive integers with $m_i\omega_i\asymp1$. Given a fixed $C>0$, there is a fixed $\delta>0$ such that, for every set
$$
  \mathcal S\subset\{\mathbf j\in\mathbf Z_{\ge0}^p:\ \omega_i j_i\le C
                              \ \text{for every } i\}
$$
whose weights lie in an interval of length $3\delta$, the evaluation matrix
$$
       \left(\prod_i\binom{j_i}{a_i}\right)_{
          \mathbf j\in\mathcal S,\ 0\le a_i<m_i}                \tag{4}
$$
has full row rank for all sufficiently late members of the sequence, uniformly in the set and interval.

**Proof.** Otherwise take a subsequence with interval lengths tending to zero and a nonzero polynomial $C_*(\mathbf X)=\sum_{\mathbf j\in\mathcal S} c_{\mathbf j}\mathbf X^{\mathbf j}$ from a left kernel. Its expansion at $\mathbf1$ has zero coefficients on the entire indicated rectangle. Thus $\nu_\omega(C_*)\ge\min_i m_i\omega_i\gg1$. Its weighted degree sum is bounded by $pC$, and its width tends to zero. This contradicts Lemma 1.

## 4. A power criterion for separate scales

Consider sequences with a fixed number of groups $g$. Group $g$ has $t_g\ge1$ variables $\mathbf Z_g$ and positive integral weights $s_{gj}$ of one order of magnitude $s_g$, so $s_{gj}\asymp s_g\to\infty$. Assume the whole vector $\mathbf s=(s_{gj})$ satisfies (2). Let $R_g\in\mathbf Q[\mathbf Z_g]$ have bounded degrees, constant term one and $H(R_g)\le q^{o(s_g)}$. The numbers $t_g$ are fixed along the sequence. All polynomials and all weights may vary. Write $z_{gj}=q^{-s_{gj}}$.

**Lemma 3.** If the rational number
$$
                        \prod_g R_g(\mathbf z_g)                 \tag{5}
$$
is a $k$-th power at each member of the sequence, then for every sufficiently late member each $R_g$ is a $k$-th power in its own rational polynomial ring.

We first prove Lemma 3 for exact powers. For the extension to $\Gamma$, proved at the end of §6, groups within one order of magnitude will be treated as a single group.

Suppose otherwise. Retain a sequence with at least one offending group at each step. Write $f_g=R_g^{1/k}$ for the formal power series of constant term one and $y=\prod_g f_g(\mathbf z_g)$. These series converge to the positive real branches for large weights, since $R_g-1$ is a sum of a bounded number of terms whose absolute values at $\mathbf z_g$ tend to zero. Hence $y\in\mathbf Q$.

Take the auxiliary integer
$$
            B=(\max_{g,j}s_{gj})^2,\qquad
            M_g=\lfloor B/s_g\rfloor,\qquad
            L_g=\lfloor M_g/(4t_g)\rfloor .
$$
Thus every $M_g\to\infty$, $\sum_g M_g=o(B)$, and $s_g M_g\sim B$. The denominator of $y$ is bounded by $q^{o(B)}$, since even the denominator of $y^k$ is at most $q^{O(\max_g s_g)}$. Put $D_{gj}=\deg_{Z_{gj}}R_g$ and
$$
     \tau=\sum_{g,j} (M_g D_{gj}+L_g)s_{gj}\asymp B,\qquad
     G_0=\prod_g R_g^{M_g+1/k}.
$$
The term $L_g$ allows multiplication by an auxiliary polynomial below. By unique factorization $G_0$ is not a polynomial. Indeed the $R_g$ have disjoint variables and constant term one, so an irreducible factor with multiplicity indivisible by $k$ in one group persists in $G_0^k$.

**An interval of indices.** Use Lemma 2 with weights $\omega_{gj}=s_{gj}/B$ and $m_{gj}=L_g$. Choose $C$ larger than a uniform bound for $\tau/B+3$, then take $\delta$ from that lemma, decreasing it if necessary so $0<\delta<1$. The matrix in (4) has full row rank on
$$
  \mathcal S=\{\nu\ge0:\ \tau<\mathbf s\cdot\nu\le \tau+3\delta B\}.
                                                               \tag{6}
$$
All multi-indices are integral. We exhibit an integer box $\mathcal R\subseteq\mathcal S$ and a polynomial $J\in\mathbf Z[\mathbf Z]$, with
$$
 \begin{split}
     &\tau+\delta B\le\mathbf s\cdot\nu\le\tau+2\delta B
                            \quad(\nu\in\mathcal R),\\
     &|\mathcal R|\gg\prod_g M_g^{t_g},\qquad
             \deg_{Z_{gj}}J\le L_g,\qquad
             \log\max(2,\|J\|_\infty)=O(\log B),\\
     &G=JG_0=\sum_{\nu\ge0}g_\nu\mathbf Z^\nu,\qquad
                               g_\nu\ne0\quad(\nu\in\mathcal R).
 \end{split}                                                    \tag{7}
$$
Here $\|J\|_\infty$ is the largest absolute coefficient.

Let $\mathcal E=\sum_{g,j}s_{gj} Z_{gj}\partial_{Z_{gj}}$ and $R=\prod_g R_g$. The identity
$$
 R\mathcal E G_0=G_0\sum_g (M_g+1/k)(\mathcal E R_g)(R/R_g)
$$
prevents long gaps. Both polynomial multipliers have weighted degree at most $D=\sum_{g,j} D_{gj}s_{gj}=o(B)$. The right-hand multiplier has constant term zero and $R(0)=1$. Thus at weight $l>0$, each coefficient of $G_0$ multiplied by $l$ is a linear combination of coefficients at weights from $l-D$ to $l-1$. This is a recurrence for the individual coefficients, without summing together monomials of equal weight. A gap of $D$ consecutive positive weights would propagate forever, making $G_0$ a polynomial.

Choose $\nu_0$ with nonzero coefficient in $G_0$ and weight between $\tau+5\delta B/4$ and $\tau+3\delta B/2$. Use the box with lower corner $\nu_0$ and side differences $\lfloor\kappa M_g\rfloor$ in each coordinate of group $g$. For sufficiently small fixed $\kappa>0$ these are at most $L_g$, and the weight increases by at most $\delta B/2$. This gives the first two size assertions. Give $J$ a variable coefficient at every monomial of the translated box $\mathcal R-\nu_0$. For every $\nu\in\mathcal R$ the coefficient of $\mathbf Z^\nu$ in $JG_0$ is a nonzero linear form in these variables, by the coefficient at $\nu_0$. If the variables are chosen independently from $0,\ldots,|\mathcal R|$, each form vanishes with probability at most $1/(|\mathcal R|+1)$. A simultaneous nonvanishing choice exists and gives (7).

## 5. Selecting a single coefficient

Choose $|\mathcal S|$ independent columns of the matrix (4) restricted to $\mathcal S$. The entries have absolute value $\le\exp(O(\sum M_g))$, since every coordinate of $\nu\in\mathcal S$ is $O(M_g)$ in its group. By (7) the number of rows outside $\mathcal R$ is at most $(1-\varepsilon_0)|\mathcal S|$ for some fixed $\varepsilon_0>0$. Here we use
$$
             |\mathcal S|\le\prod_{g,j}L_g\ll\prod_g M_g^{t_g}.
$$
There is a nonzero integer combination of the selected columns, of coefficient size $\exp(O(\sum M_g))$, vanishing on $\mathcal S\setminus\mathcal R$. Indeed, test all coefficient vectors with entries from $[0,H_*]\cap\mathbf Z$. The number of possible restrictions is at most
$$
      (1+2H_*|\mathcal S|\exp(O(\sum M_g)))^{(1-\varepsilon_0)|\mathcal S|}.
$$
With $H_*=\lceil\exp(C_*\sum M_g)\rceil$ and a sufficiently large fixed $C_*$, this is less than the number of vectors. Take the difference of two giving the same restriction.

Let $W_0$ be the polynomial in the indices from this binomial combination. By independence it is nonzero at some $\nu_*\in\mathcal R$. For each coordinate interval $[A,B']$ in the box, kill the integers other than the chosen coordinate by multiplying $W_0$ by two polynomials, one for each of the subintervals on either side. For the subinterval $[a,b]$ use $\binom{x-a}{b-a+1}$, which vanishes exactly there among the integers. An empty side contributes 1. This gives a polynomial $W$ such that
$$
         W(\nu_*)\ne0,\qquad W(\nu)=0\quad
                    (\nu\in\mathcal S,\ \nu\ne\nu_*).           \tag{8}
$$
Its total degree within group $g$ is at most $M_g$, by the two degree allowances $L_g-1$ and $\lfloor\kappa M_g\rfloor$ in each coordinate. It has integer coefficients of size $\exp(O(\sum M_g))$ in the binomial basis. Indeed it is integer-valued with that size bound on the grid $[0,M_g]$ in the coordinates of each group. Apply finite differences at zero in each variable to recover its coefficients. In particular
$$
                 |W(\nu)|\le \exp(O(\sum M_g+|\nu|_1))
                                 \qquad(\nu\ge0).              \tag{9}
$$
**Derivatives and denominators.** The commuting Euler operators $\mathcal D_{gj}=Z_{gj}\partial_{Z_{gj}}$ give
$$
 \begin{split}
     W(\mathcal D)G(\mathbf Z)
       &= Q(\mathbf Z)\prod_g f_g(\mathbf Z_g)
        = \sum_{\nu\ge0} W(\nu)g_\nu\mathbf Z^\nu, \\
      &\quad \deg_{Z_{gj}}Q\le M_g D_{gj}+L_g .
 \end{split}                                                     \tag{10}
$$
The polynomial $Q$ has a common denominator of size at most $q^{o(B)}$. This notation bounds the size and makes no restriction on the prime divisors.

We verify (10) term by term in the binomial basis for $W$. For any formal series $U$,
$$
 \binom{\mathcal D}{\mathbf a}U
   =\mathbf Z^{\mathbf a}[\mathbf Y^{\mathbf a}]U(\mathbf Z+\mathbf Y)
$$
by checking monomials. Apply this to $G=J\prod_g R_g^{M_g+1/k}$. The multi-index in group $g$ has total size at most $M_g$. After extracting $\prod f_g$, replace the shifted power in each group, suppressing the subscript $g$, by
$$
   \sum_{v=0}^{M}\binom{M+1/k}{v}
                R(\mathbf Z)^{M-v}
                       (R(\mathbf Z+\mathbf Y)-R(\mathbf Z))^v .
$$
Terms with $v>M$ cannot contribute. The total degree in each pair $Z_j,Y_j$ is at most $M D_j$, plus $L_g$ from $J(\mathbf Z+\mathbf Y)$. Extracting $\mathbf Y^{\mathbf a}$ and multiplying by $\mathbf Z^{\mathbf a}$ preserves this upper bound.

For $v\ge0$, $k^{2v}\binom{M+1/k}{v}$ is integral. At a prime $\ell\nmid k$, approximate $M+1/k$ by nonnegative integers modulo arbitrarily high powers of $\ell$ and use the polynomial formula for the binomial coefficient. At $\ell\mid k$ the denominator valuation is at most $v\,v_\ell(k)+v_\ell(v!)\le2v\,v_\ell(k)$. Hence if $C_g$ clears the coefficients of $R_g$, the common denominator for $Q$ divides $\prod_g (k^2 C_g)^{M_g}$, at most $q^{o(B)}$.

For every fixed $C'>0$ the $g_\nu$ with $\mathbf s\cdot\nu\le C'B$ have a common denominator of size at most $q^{o(B)}$. Indeed in the expansion in powers of $R_g-1$, the binomial index is at most the coordinate sum in its group, hence $O_{C'}(M_g)$. We also have, uniformly for all nonnegative indices,
$$
                 |W(\nu)g_\nu|
                   \le q^{o(B)+o(1)\,\mathbf s\cdot\nu}.         \tag{11}
$$
To see this, the absolute value of $\binom{M+1/k}{v}$ is at most $2^M$ by convolution with the series of $(1+X)^{1/k}$, whose coefficients have absolute values at most one. In group $g$ the sum norm of the coefficients of $R_g-1$ is at most $q^{o(s_g)}$. Raising this to at most the coordinate sum of $\nu$ in that group costs at most $q^{o(1)\mathbf s\cdot\nu}$. The number of choices of binomial indices grows at most exponentially in $1+|\nu|_1$ with a fixed base. The sum norm of $J$ is polynomial in $B$. Apply (9), using $\sum M_g=o(B)$ and $|\nu|_1\le\mathbf s\cdot\nu/\min s_{gj}$.

## 6. The nonzero tail

At $\mathbf Z=\mathbf z$, let
$$
 E=\sum_{\mathbf s\cdot\nu>\tau}W(\nu)g_\nu q^{-\mathbf s\cdot\nu}.
$$
The series converges absolutely by (11). Up to weight $\tau+3\delta B$ the only nonzero summand is the one at $\nu_*$ in (8). Its magnitude lies between $q^{-\tau-2\delta B-o(B)}$ and $q^{-\tau-\delta B+o(B)}$ by (7), (11), integrality of $W(\nu_*)$ and the bounded denominator just proved. Later summands contribute at most $q^{-\tau-3\delta B+o(B)}$ in absolute value, since the number of indices of weight $j$ is at most $(j+1)^{\sum t_g}$. Hence
$$
             0<|q^\tau E|\le q^{-\delta B+o(B)} .
$$
But (10) yields
$$
       q^\tau E= q^\tau y\,Q(\mathbf z)
          -\sum_{\mathbf s\cdot\nu\le\tau}
                     W(\nu)g_\nu q^{\tau-\mathbf s\cdot\nu}.
$$
The powers of $q$ in the second term are integral, and $q^\tau$ clears the monomial denominators of $Q(\mathbf z)$ by the definition of $\tau$. All remaining denominators have a common multiple of size at most $q^{o(B)}$. A nonzero rational of this type cannot have the displayed small absolute value. This proves Lemma 3.

**Finite classes.** The conclusion still holds if the number (5) has class in a fixed finite subgroup $\Gamma$. Otherwise select a sequence of counterexamples whose products have the same class. Pair each tuple with a later one so that the smallest weight of the second divided by the largest of the first tends to infinity. The product of the first with the $(k-1)$-st power of the second is a rational $k$-th power. The combined groups in disjoint variables satisfy (2). For any fixed integer relation involving the later tuple, its nonzero part there dominates the contribution from the first tuple. The bounded degrees and coefficient estimates persist on raising to $k-1$. Lemma 3 now makes each polynomial in the first tuple a $k$-th power, a contradiction.

## 7. Variable polynomials and a bounded substitution

**Grouping arbitrary exponents.** Pass to a subsequence so that all pairwise ratios between the $b_i$ converge in $[0,+\infty]$. Group exponents by ratios with finite positive limits and order the groups by increasing scale. In each group put $s_g=\min_{i\in g}b_i$. There are positive real numbers $\gamma_{gj}$, $1\le j\le t_g$, linearly independent over $\mathbf Q$ within each group, and fixed positive integer vectors $\mathbf a_i$, such that
$$
             r_i:=\lim b_i/s_g=\sum_{j=1}^{t_g} a_{ij}\gamma_{gj}.
$$
To see this, identify the rational span of the $r_i$ with $\mathbf Q^t$ by a basis. Write $\ell:\mathbf R^t\to\mathbf R$ for the corresponding real linear functional, so $r_i=\ell(v_i)>0$ for rational vectors $v_i$ spanning $\mathbf Q^t$. In the affine hyperplane $\ell=1$ take a simplex containing the finite set $v_i/\ell(v_i)$ in its relative interior. Approximate the vertices by $w_j/\ell(w_j)$ with rational vectors $w_j$ and $\ell(w_j)>0$, preserving containment in the interior. The $w_j$ are independent. In this basis every $v_i$ has strictly positive rational coordinates. Divide all $w_j$ by a common denominator of those coordinates to make the new coordinates integral. Their images under $\ell$ give the asserted $\gamma_{gj}$, with independence because $\ell$ is injective on $\mathbf Q^t$. The one-dimensional case is immediate.

Put $s_{gj}=\lfloor\gamma_{gj}s_g\rfloor$ and $h_i=\sum_j a_{ij}s_{gj}$ for $i\in g$. Thus $h_i=b_i+o(s_g)$, and the combined weights $s_{gj}$ satisfy (2). For any fixed nonzero integer vector, the part on the largest group where it is nonzero has a nonzero limit after division by that group's $s_g$, while all smaller groups are negligible.

**Proof of Theorem C.** The reverse implication follows by setting $T=1$. Positivity is immediate for sufficiently small $\epsilon$ and large $B_0$. If the forward implication fails, take counterexamples with $\min b_i\to\infty$ and $\log H(P_i)=o(b_i)$, using $\epsilon\to0$. Use the grouping just described, and put
$$
    R_g(\mathbf Z_g)=
             \prod_{i\in g} P_i(q^{h_i-b_i}\mathbf Z_g^{\mathbf a_i}).
$$
The degrees are bounded, the constant terms are one, and the coefficient heights are $q^{o(s_g)}$ since $h_i-b_i=o(s_g)$. The product (5) equals $V$. Apply Lemma 3 with finite classes, then substitute $Z_{gj}=q^{-s_{gj}}T^{s_{gj}}$. This gives a $k$-th power identity for $\prod_i P_i(q^{-b_i}T^{h_i})$. We reduce the exponents without changing the coefficients.

**Lemma 4.** Let $B_i\in\mathbf Q[T]$, $1\le i\le r$, have degree at most $d$ and constant term one. If $\prod_i B_i(T^{h_i})$ is a $k$-th power for positive integers $h_i$, then it is possible to replace the $h_i$ by positive integers at most $(rd)^{r-1}$, retaining this property.

**Proof.** Among the remaining factors start a set $I$ with an index of largest exponent $N$, and set $u=\gcd_{i\in I} h_i$. If the partial product has a root of multiplicity nonzero modulo $k$, its orbit under multiplication by the $u$-th roots of unity gives $u$ distinct such roots. None is zero. Every one must also be a root of some remaining factor outside $I$. Each root of $B_j$ for $j\notin I$ accounts for at most $\gcd(u,h_j)$ elements of this orbit, by the homomorphism $\zeta\mapsto\zeta^{h_j}$ on $u$-th roots of unity. Thus some $j\notin I$ has $\gcd(u,h_j)\ge u/(rd)$. Adjoin that $j$ and repeat.

When the partial product has all multiplicities divisible by $k$, it is a rational polynomial $k$-th power by factorization and the constant term. Divide all its substitution exponents by $u$. This preserves the power property, because substitution $T\mapsto T^u$ preserves the multiplicities of nonzero roots. The new exponents are at most $N/u\le(rd)^{|I|-1}$. Remove this group of factors in their original form, leaving another $k$-th power. Repeating proves Lemma 4, and applying it to $B_i(T)=P_i(q^{-b_i}T)$ proves Theorem C.

**Proof of Corollary D.** Reduce exponents modulo $k$ and omit zero exponents. For the minus sign apply Theorem C to $(1-t_iX)^{e_i}$ with $1\le e_i<k$. In the resulting identity choose an index with largest $m_i$. The root
$$
                    \lambda_i^{-1/m_i}\exp(2\pi\mathrm i/m_i)
$$
cannot occur for a smaller exponent since its argument would fail to become zero modulo $2\pi$. An equal exponent would require the same $\lambda_i$. Its multiplicity is $e_i$, a contradiction. This proves the minus case. Rewriting the plus factors now gives the mixed rule, since $\lambda_i^2=t_i^2q^{-2b_i}$ satisfies the same height hypothesis. With plus signs only, a nonzero exponent at the largest surviving original argument cannot be canceled by the square of a smaller one, since all arguments lie between zero and one eventually. For the benchmark rows take $q=29,\ k=2,\ \lambda=169^{-1}q^{-2b}$. The removed leading term $169 q^{2b}$ is a square.

## 8. Proof of the grid theorem

We prove Theorem A by induction on $r$, the assertion being immediate for constants and for $F=0$. If the solution set is contained in finitely many proper rational affine hyperplanes, parametrize the integral points of each nonempty hyperplane by $\mathbf n=\mathbf c+M\mathbf u$ with $r-1$ parameters. This is possible by the integer kernel of one linear equation. Apply induction to the Laurent polynomial obtained by substitution and compose the parametrizations and identities.

Otherwise enumerate all proper rational affine hyperplanes. At step $l$ choose a solution avoiding the first $l$. Along this sequence every nonconstant integral affine function of $\mathbf n$ tends to infinity in absolute value, since each fixed value defines one of the excluded hyperplanes. Two useful facts follow.

* A nonzero rational Laurent polynomial cannot vanish infinitely often at these inputs. The exponents of its distinct monomials differ by unbounded gaps, so a term of largest exponent dominates in absolute value.
* An equality between fixed rational functions that holds at infinitely many such inputs, with nonzero denominators there, is an identity. Clear the denominators and use the first fact.

After extracting a subsequence the same monomial of $F$ is largest throughout. Write
$$
  F(q^{\mathbf n})=c q^{\mathbf e\cdot\mathbf n}
          \left(1+\sum_{i=1}^{l} c_i q^{-b_i}\right),\qquad
  b_i=(\mathbf e-\mathbf e_i)\cdot\mathbf n\to+\infty .
$$
Here $c,\ c_i$ are nonzero rationals and $\mathbf e_i$ are the other exponents of $F$. The class of the parenthesis lies in the finite subgroup generated by $\Gamma,[q],[c]$. The case of an empty sum is included by taking the parenthesis equal to one.

Group the $b_i$ as in §7 and form partial sums, starting with $L_0=1$,
$$
              L_g=L_{g-1}+\sum_{i\in g}c_i q^{-b_i}.
$$
All tend to one. The logarithmic height of $L_{g-1}$ is $o(s_g)$, since the preceding exponents are $o(s_g)$ and their number is bounded. Telescoping the ratios $L_g/L_{g-1}$ makes the scales separate. Use the polynomials
$$
 R_g(\mathbf Z_g)=1+\sum_{i\in g}\frac{c_i}{L_{g-1}}\,
                        q^{h_i-b_i}\mathbf Z_g^{\mathbf a_i}.
$$
Here $L_{g-1}$ is the numerical rational value at the chosen input. We have $R_g(\mathbf z_g)=L_g/L_{g-1}$, so (5) is precisely the parenthesis above. Lemma 3 with finite classes makes each $R_g$ a polynomial $k$-th power.

It is important that the roots at the inputs can now be given by **fixed rational functions**. The polynomial root with constant term one has total degree at most a fixed $D$ bounding the degrees of the $R_g$. Obtain it by truncating the formal binomial series $(1+(R_g-1))^{1/k}$ to total degree $D$ in $\mathbf Z_g$. Since the $\mathbf a_i$ are fixed positive vectors, only finitely many products and a fixed list of rational coefficients are needed. Each occurrence of the $i$-th nonconstant term on evaluation contributes $c_i q^{-b_i}/L_{g-1}$. Both $q^{-b_i}$ and $L_{g-1}$ are fixed Laurent polynomial functions of the input $q^{\mathbf n}$. Thus the product of the evaluated roots is $W(q^{\mathbf n})$ for a fixed rational function $W$. The two facts above yield the identity
$$
                    F(\mathbf X)=c\mathbf X^{\mathbf e} W(\mathbf X)^k.
$$
Unique factorization in the rational Laurent polynomial ring gives $W$ in that ring, since its $k$-th power lies there.

Partition $\mathbf Z^r$ into residue classes $\mathbf c+k\mathbf Z^r$. On each, the Laurent polynomial obtained by substitution is a $k$-th power times the constant $c q^{\mathbf e\cdot\mathbf c}$. If the class of this constant lies in $\Gamma$, the entire coset qualifies with the asserted identity. Otherwise only zeros of $W$ qualify. These lie in a finite union of proper rational affine hyperplanes. Indeed in any vanishing sum of at least two monomials the two largest exponents differ by a bounded integer, depending on $q$ and the coefficients, by dominance. A monomial has no zeros on this grid. Parametrize each hyperplane in the residue coordinates and apply induction to the original condition restricted to it. This proves Theorem A.

## 9. Signed digits of a root

Fix a sign pattern of length at most $L$ and apply Theorem A with trivial $\Gamma$ to $F=\sum_j\pm X_j$. On each coset the polynomial root $A$ has coefficients in $\mathbf Z[1/q]$. Indeed $A^k$ has coefficients there, and the Laurent polynomial ring over $\mathbf Z[1/q]$ is a unique factorization domain, hence integrally closed. Evaluating at powers of $q$ and absorbing denominators into shifts represents either $y$ or $-y$ by a bounded number of fixed integer multiples of powers of $q$, now possibly with negative exponents. The terms with negative exponents have bounded total absolute value, and their sum is an integer since all remaining terms are integral. Replace that integer by a bounded number of signed ones. Expanding the fixed integer coefficients into repetitions proves B(1), since there are finitely many cosets and sign patterns.

Signs matter. With $X=29^n$ the integer $Y=X^4+3X^3-X^2+3X+1$ satisfies
$$
             Y^2=X^8+6X^7+7X^6+21X^4+7X^2+6X+1 .
$$
This square has seven nonzero base-29 digits. In $Y=X^4+2X^3+(X-1)X^2+3X+1$ the factor $X-1$ gives $n$ consecutive digits equal to 28.

## 10. Four binary digits over a number field

Fix a finite normal extension of $\mathbf Q$ containing $K$ and the $k$-th roots of unity. Nonzero rationals that are $k$-th powers in $K$ give a finite subgroup of $\mathbf Q^\times/\mathbf Q^{\times k}$. Indeed to $z\in K^\times$ with $z^k\in\mathbf Q$ associate the list of $\sigma(z)/z$ for the automorphisms of the extension. Every entry is a $k$-th root of unity, and identical lists imply a rational ratio.

Suppose infinitely many triples $0<a<b<c$ give such powers $1+2^a+2^b+2^c$. Apply Theorem A to $1+X_1+X_2+X_3$ and the finite subgroup above. Some coset of positive rank contains infinitely many triples. Choose a qualifying point on it as origin for the parametrization. The four coefficients at that origin are distinct integral powers of 2. Combine equal monomial directions, and restrict to an integral line separating the remaining directions. Such a line exists by avoiding finitely many proper hyperplanes. At least two directions remain because one is zero and the parameter matrix has positive rank. Factoring out the lowest power of the line variable leaves a polynomial
$$
                  f(T)=a_0+\cdots+a_D T^D,\qquad a_0a_D\ne0,
$$
with two to four nonzero coefficients. They are positive integers of total binary digit count four, since the four original powers were distinct. The Laurent identity implies that $f/a_0$ is a polynomial $k$-th power of constant term one, by taking the lowest term on both sides.

We show this is impossible. A polynomial with $t$ nonzero terms has no nonzero root of multiplicity $\ge t$. Apply $1,T\partial_T,\ldots,(T\partial_T)^{t-1}$ and use the Vandermonde determinant on the exponents. Thus $k\le t-1$, leaving only $k=2,3$ and $t=3,4$.

Write the $k$-th root as a polynomial of degree $h=D/k$. With three terms, all coefficients of the root through degree $h$ are determined by $1+u T^m$ where $m$ is the smallest positive exponent of $f$ and $u=a_m/a_0>0$. With four terms, say at $0,m,n,D$, the same is true if $n>h$. Otherwise replace $f$ by its reciprocal and renormalize, which works because $D-m>h$. Hence the root is the truncation
$$
                \sum_{j=0}^J \binom{1/k}{j}u^jT^{jm},
                          \qquad J=\lfloor h/m\rfloor .
$$
Its degree forces $h=Jm$ with $J\ge1$. If $J\ge2$, the last two nonzero coefficients have opposite signs. The leading and immediately preceding coefficients in the $k$-th power as a polynomial in $T^m$ would also have opposite signs. This contradicts positivity.

Thus the root is a binomial. For $k=2$, the three coefficients $A,B,C$ obey $B^2=4AC$. Exactly one has a nontrivial odd part, since the three binary digit counts are $1,1,2$ in some order. This contradicts the equality of odd parts. For $k=3$ all four coefficients must be powers of two. The first three obey $B^2=3AC$, also impossible. This proves B(2).

## 11. Sparse representatives of a benchmark squareclass

In fact let $q\ge2,\ c>0$ be integers and put $F_b=1+c q^{2b}$. For each sign pattern of length at most $L$ use Theorem A for the square condition on
$$
                       (1+c X_0^2)\sum_j\pm X_j .
$$
Of the finitely many cosets, those with constant first coordinate account for finitely many $b$. On every other coset, the first factor becomes $1+c q^{2b_0}\mathbf T^{2\mathbf v}$ with $\mathbf v\ne0$. This is squarefree in the rational Laurent polynomial ring. A logarithmic derivative in any direction $j$ with $v_j\ne0$ is a nonzero monomial and thus a unit. Since the product is a square, the first factor divides the Laurent polynomial representing $H$.

The divisibility holds over $\mathbf Z[1/q]$ by Gauss's lemma, since the binomial is primitive by its coefficient one. After evaluation $H/F_b\in\mathbf Z[1/q]$, so $F_b\mid H$ because $F_b$ is coprime to $q$. Taking $q=29,c=169$ proves B(3). For $F_b=D_bY_b^2$ and $H=D_b C^2$, it yields $Y_b\mid C$. A proper positive square removal gives $0<H<F_b$, hence cannot have bounded signed digit count along any infinite sequence of distinct rows.

**A multiplicative strengthening.** Fix $k\ge2,\ \Gamma,\ r,\ t,\ L$ with $r,t,L$ positive integers. Take distinct sufficiently large $b_1,\ldots,b_r$, and nonzero integers $H_1,\ldots,H_t$ of signed base-29 weight at most $L$. If
$$
             \left[\prod_{i=1}^r F_{b_i}^{e_i}
                         \prod_{j=1}^t H_j^{a_j}\right]\in\Gamma,
             \qquad 0< e_i<k,\quad 0\le a_j<k ,
$$
then there is an assignment $\mu:\{1,\ldots,r\}\to\{1,\ldots,t\}$ to indices with $a_{\mu(i)}>0$ such that
$$
                    \prod_{i:\,\mu(i)=j} F_{b_i}\ \mid\ H_j
                                    \quad(1\le j\le t).
$$
In particular the classes of a fixed number of late rows stay independent even if one allows a bounded number of extra factors $29^m\pm1$ with arbitrary positive $m$.

To prove the assertion, apply Theorem A to the product with the indicated powers. There are finitely many exponent choices and sign patterns. On any relevant coset all row coordinates are nonconstant, since the finite list of constant coordinates is eventually excluded. Write the row polynomials as
$$
                   1+A_i^2\mathbf T^{2\mathbf v_i},\qquad
                   A_i=13\cdot29^{c_i},\qquad \mathbf v_i\ne0.
$$
Each is irreducible over $\mathbf Q$ in the Laurent ring. Indeed a unimodular monomial change reduces the direction to $(h,0,\ldots,0)$, $h\ge1$. After inverting the first variable the claim reduces to irreducibility of $T^{2h}+A_i^2$. For any root $\alpha$, one has $\alpha^h=\pm\mathrm i A_i$, hence $\mathrm i\in\mathbf Q(\alpha)$. Over $\mathbf Q(\mathrm i)$ the degree is $h$ by Eisenstein at $3+2\mathrm i$, since $13=(3+2\mathrm i)(3-2\mathrm i)$ and 29 is a unit there. The degree over $\mathbf Q$ is therefore $2h$. Irreducibility persists on adjoining independent Laurent variables.

The row polynomials are pairwise nonassociate on a coset containing a tuple of distinct rows. Matching their two terms in order would force equal coordinates, and matching them in reverse would give $A_i^2 A_{i'}^2=1$, impossible at 13. The Laurent identity now forces each row polynomial to divide one of the polynomials representing an $H_j$ with $a_j>0$. Choose any such $j=\mu(i)$. The product assigned to a single $j$ divides that polynomial by unique factorization. It is primitive over $\mathbf Z[1/29]$ by Gauss's lemma. Evaluating as above proves the simultaneous divisibility, even when the row values have common prime factors.

For the last assertion take $H_j=29^{m_j}\pm1$. On the coset its polynomial has the form $29^u\mathbf T^{\mathbf w}\pm1$. If it is a nonzero constant it is a unit. Otherwise it cannot be divisible by a row polynomial. In the coordinates reducing the row direction to the first axis, specialize the first variable at a root of the row polynomial and leave the others free. Vanishing would require every other exponent to be zero. The first exponent must also vanish since that root has nonzero 13-adic valuation while $29^u$ is a 13-adic unit. This proves the assertion. The number of allowed factors here is fixed independently of the row indices.

## 12. Verification and scope

[PowerGrid.lean](../lean/PowerGrid.lean) proves the Sylvester permutation inequality for arbitrary degrees, the interval consequence of the support recurrence, the last rational comparison in the tail argument, the assignment and product of distinct prime factors before evaluation, and several elementary consequences in §§7, 9 and 11. The elimination, interpolation, asymptotic height estimates, grid theorem and applications as a whole are mathematical arguments in this note.

[power_grid.py](../scripts/power_grid.py) uses only exact arithmetic. It checks 51 nonzero resultants, five full-row-rank binomial matrices and a rank-deficient control, and 15,768 coefficients including zeros in 24 Euler quotient boxes. It also checks the strict tail comparison for $R(T)=(1+T/169)(1+T^2/169)$ at $T=29^{-256}$, using $k=2,3,4,6$. The interval endpoints are rational and their powers are compared exactly. The script tests the signed-digit example, enumerates four-bit squares below $2^{64}$ in $\mathbf Q(\sqrt3,\sqrt5,\sqrt7)$ and certifies independent squareclasses by Legendre symbols on four finite sets. It also checks 462 product relations for pairs of rows sharing numerical prime factors. No experiment gives an effective threshold for the theorems.
