# An absolute exponent bound for five digits in any base

**Abstract.** Suppose $q,Y\ge2$ are integers, $Y\equiv1\bmod q$, and $Y^k$ has at most five nonzero digits in base $q$. We prove $k<10^{21}$. This removes the middle-exponent condition in a five-term equation of Darsana, Nair and Rout. The proof uses a determinant and a translation argument in dimension at most five. One minor works at all primes of the base. We give explicit constants throughout.

## 1. Statement

**Theorem 1.** Suppose $q,Y\ge2$ and $k\ge1$ are integers with
$$
        Y^k=1+\sum_{j=1}^{t} c_j q^{m_j},\qquad
           0<m_1<\cdots<m_t,\quad 1\le c_j<q,\quad 1\le t\le4 ,
                                                                  \tag{1}
$$
where the digits and positions are integers. Let $r$ be the multiplicative order of $Y$ modulo $q$. Then
$$
                       r\mid k,\qquad k/r<10^{21}.
$$
In particular $k<10^{21}$ if $Y\equiv1\bmod q$ or if $\gcd(k,\varphi(q))=1$, since $r\mid\varphi(q)$. The second case with $t=4$, $k$ prime and all $c_j=1$ is the problem in [Darsana, Nair and Rout, Theorem 1.2 and §5](https://arxiv.org/pdf/2610.08310#page=3). Their theorem assumes that $m_2/m_3$ has a specified positive lower bound, and [the concluding remark](https://arxiv.org/pdf/2610.08310#page=16) asks about removing it. The bound here is independent of $q$ and of all positions. See also [Bennett, Bugeaud and Mignotte, §5, Remark 2](https://www.math.unistra.fr/~bugeaud/travaux/BBMshortDEF.pdf#page=10). For $t=1$ the example $Y=2,\ q=2^k-1,\ k\ge2$ shows why the order appears.

We give a direct proof. A more general interpolation argument for arbitrarily many terms uses an induction on dimension. With at most four terms after 1, we can instead use a single chain of algebraic sets.

## 2. Scales

By (1), $Y$ is a unit modulo $q$ and $r\mid k$. Replace $Y,k$ by $Y^r,k/r$. Henceforth $Y\equiv1\bmod q$. Assume $k\ge10^{21}$, and put
$$
 A=\log_q Y,\quad K=\log k,\quad B=m_t,\qquad
                 \Delta=170 K .
$$
All logarithms without subscripts are natural. We have
$$
       A\ge1,\qquad B\le k A<B+1,\qquad
                   K>48,\qquad k/K^5>3.5\cdot10^{12}.                    \tag{2}
$$
For the last inequality, $u/(\log u)^5$ increases for $u>\exp(5)$, and $48<21\log 10<49$.

Start with the list $1,m_1,\ldots,m_t$, in which the first 1 represents the constant term even if $m_1=1$. Place a break between successive entries when the ratio of larger to smaller exceeds $\Delta$. There is at least one break, since otherwise $B\le\Delta^4$, contrary to (2). Number the groups $0,\ldots,n$, with least and greatest entries $s_i,S_i$ and ratio $\rho_i=S_i/s_i$. Put $b=s_n$. Then
$$
 \begin{split}
   1\le n\le t\le4,\qquad &s_0=1,\quad s_{i+1}>\Delta S_i,\\
                         &\frac{B}{b}\prod_{i=0}^{n-1}\rho_i
                                   \le\Delta^{t-n}\le\Delta^{4-n}.
 \end{split}                                                     \tag{3}
$$
The product counts each ratio inside a group once. In particular
$$
           B\ge0.99 kA,\qquad
        \frac bA\ge\frac{0.99 k}{\Delta^3}>5\cdot10^{5} K^2,
                    \qquad b>10^9 .                          \tag{4}
$$
Indeed $B>kA-1$, and $0.99\cdot3.5\cdot10^{12}/170^3>5\cdot10^5$.

Let $W_i$ be the sum of all the terms in groups zero through $i$, including 1. For $i<n$ put
$$
              \lambda_0=W_0,\qquad
              \lambda_i=W_i/W_{i-1}\quad(1\le i<n).
$$
These are positive rational units at all primes dividing $q$. We have $W_i<q^{S_i+1}$. In rational numbers with denominators prime to $q$,
$$
         Y^k\equiv\prod_{i=0}^{n-1}\lambda_i\bmod q^b,\qquad
                   \lambda_i\equiv1\bmod q^{s_i}\quad(1\le i<n).
                                                                  \tag{5}
$$
## 3. A grid and an evaluation matrix

Use the group $G=\mathbf C^n\times\mathbf C^\times$, with addition in the first factor and multiplication in the second. Write its law as addition. For integer parameters $a,l_0,\ldots,l_{n-1}$ take the point of $G$ given by
$$
  x=a+k l_0,\qquad y_i=l_i-l_{i-1}\ (1\le i<n),\qquad
                   z=Y^a\prod_{i=0}^{n-1}\lambda_i^{l_i}.
                                                                  \tag{6}
$$
This mapping preserves sums. Take
$$
   U=D_0=\lfloor b/(3 K)\rfloor,\quad
          D_i=\lceil b/s_i\rceil\ (1\le i<n),\quad
          T=\lceil9 K\rceil,\quad
          N=T\prod_{i=0}^{n-1}D_i .
$$
Equations (2)–(4) imply
$$
 \frac b{3.01 K}\le U\le\frac b{3 K},\quad
        9K\le T\le9.03 K,\quad
        b/s_i\le D_i\le 1.001 b/s_i\ (i>0),
$$
since $b/s_i>\Delta>8160$ for $0<i<n$.

Use $w_i=S_i+1$ for $0\le i<n$, except $w_0=1$ if $W_0=1$. These bound the base-$q$ logarithms of the numerators of $\lambda_i$. Also
$$
              \frac B b\prod_{i=0}^{n-1}\frac{w_i}{s_i}
                            \le 1.001^n\Delta^{4-n}.             \tag{7}
$$
Indeed $w_i\le1.001 S_i$ for $i>0$. If group zero contains $j\ge1$ positive positions, $w_0\le\Delta^j+1\le1.001\Delta^j$. Otherwise $w_0=1$. Count the other ratios as in (3).

For $n\le3$, take $C=55,\ J=\{0,\ldots,n-1\}$. For $n=4$, take $C=80,\ J=\{1,2,3\}$. In this last case all four gaps break, so $W_0=\lambda_0=1$. Define $\Omega$ by (6) on the parameters
$$
      a\ge0,\quad l_i\ge0\ (i\in J),\qquad
          A a+\sum_{i\in J}w_i l_i\le\frac{b}{C K},
               \qquad |l_0|\le U/5\ \text{if } n=4 .
$$
Write $\Omega(j)$ for all sums of $j$ points, with repetitions allowed and $\Omega(0)$ consisting of the identity. Put $I=b/(C K A)$ and $L_i=b/(C K w_i)$ for $i\in J$, with $L_0=U/5$ if $n=4$. Then $a\le I<k$, so the additive projection recovers $a,l_0$ from $x$, then the other parameters successively. Also the $L_i$ decrease, with $1\le L_i\le D_i/4$. These follow from $S_i<b/\Delta$, the bounds on the degrees and (4).

Set $m=1+|J|$. The number of lattice points in the parameter simplex is at least its volume, by rounding down each coordinate and using unit cubes. In case $n=4$ there are additionally $2\lfloor U/5\rfloor+1\ge U/3$ choices for $l_0$. Thus $|\Omega|\ge I\prod_{i\in J} L_i/m!$, multiplied by $U/3$ in case $n=4$. By (4), (7) and the upper bounds for the degrees,
$$
   \frac{|\Omega|}{N}\ge
     \frac{0.99\,k}{K^5}
        \frac{\xi_n}{9.03\cdot1.001^7\, m!\, C^m\,170^{4-n}},
        \qquad
      \xi_n=\begin{cases}3&n\le3,\\1/3&n=4.\end{cases}
                                                                  \tag{8}
$$
Indeed each $L_i/D_i$ at $i>0$ contributes at least $s_i/(1.001 C K w_i)$. At index zero $L_0/U\ge3/(C w_0)$ for $n\le3$, whereas for $n=4$ the extra count contributes a factor $1/3$. For $n=1,2,3,4$ respectively, (8) exceeds $38,39,30,128$ by (2). In particular $|\Omega|>(n+1)!N$.

**A box within the grid.** We will use the simultaneous choices
$$
    0\le a<T,\qquad l_{n-1}=0,\qquad
                        0\le l_{i-1}<D_i\quad(1\le i<n).
$$
These all lie in the parameter range. In fact $AT<0.00002 b/K$ by (4). For $n\le3$ the sum of the $w_{i-1}D_i$ is at most $3.01 b/\Delta$, since $w_0\le2S_0$ and $w_j\le1.001 S_j$ for $j>0$. For $n=4$ omit index zero, leaving at most $2.01 b/\Delta$, and $D_1\le U/5$. Substituting $\Delta=170K$ verifies both bounds.

Form the rational matrix with one column for each point of $\Omega(n+2)$ and the $N$ rows
$$
          \binom{x}{u}\prod_{i=1}^{n-1}\binom{y_i}{v_i}\ z^j,
                   \qquad 0\le u<U,\quad 0\le v_i<D_i,\quad
                          0\le j<T .                             \tag{9}
$$
Use binomial polynomials also at negative integers. These take integral values. The polynomials in (9) are independent by their distinct leading monomials.

**Lemma 2.** The matrix has rank $N$.

## 4. A bound for affine subspaces

We prepare the proof of Lemma 2. Number the additive coordinates starting at 0, with $e_i$ the corresponding unit vectors. For a linear subspace $H\subset\mathbf C^n$ of dimension $s$ let $D(H)$ be the largest product of $D_i$ over $s$ coordinate functions independent on $H$. Set $D(0)=1$.

If $e_0\notin H$, every affine translate of $H$ contains at most
$$
                               D(H)                          \tag{10}
$$
additive projections from $\Omega$. To see this, project modulo $H$, writing $w_i$ for the image of $e_i$, and set $w_n=0$. The expression
$$
       a w_0+l_0(k w_0-w_1)+\sum_{i=1}^{n-1} l_i(w_i-w_{i+1})     \tag{11}
$$
is fixed on that translate, and $w_0\ne0$.

Choose a basis $w_i,\ i\in J$, greedily in decreasing index order. The $s$ coordinate functions with indices outside $J$ are independent on $H$, since a vector of $H$ supported on $J$ is zero. Let $f$ be the largest index for which $w_0\in\operatorname{span}(w_f,\ldots,w_{n-1})$. Thus $f\in J$, with $0\in J$ precisely if $f=0$. Write $c=l_f,\ u_i=l_i-c$ for $i<f$, and $u_i=l_i$ for $i>f$. The contribution of $c$ in (11) telescopes to $c(k w_0-w_{f+1})$.

Fix all $u_i$ outside $J$, including $u_0$ when $f>0$. Modulo the span starting at $f$, (11) determines all remaining $u_i$ with $i<f$. Indeed the corresponding columns $w_i-w_{i+1}$ are independent there by the reverse order of selection. Now reduce modulo the span starting at $f+1$. This determines $a+k c$, since $w_0$ survives. As $0\le a\le I<k$, both $a,c$ are determined. The remaining selected columns are independent by the same reverse order. Thus each choice gives at most one point. There are at most $3L_i+1\le4L_i\le D_i$ choices for each fixed parameter. For $i<f$, use $L_i\ge L_f$, $l_f\ge0$ and $|l_i|\le L_i$. This proves (10), including the possibility $s=0$.

## 5. Proof of the rank assertion

Suppose a nonzero polynomial $F$ of individual degrees less than $D_0,\ldots,D_{n-1},T$ vanishes on $\Omega(n+2)$. Define
$$
 V_j=\{g\in G:F(g+w)=0\ \text{for all }w\in\Omega(j+1)\},
                    \qquad 0\le j\le n+1.
$$
These are nested closed sets containing the identity, since $\Omega$ contains it.

**No full line.** The set $V_0$ contains no line parallel to $e_0$ with the other coordinates fixed. Suppose it did. Choose a nonzero coefficient polynomial of $F$ in $x$. It would vanish at the translates of the remaining coordinates by (6). Use the box at the end of §3. For each of its fixed tuples of the $l_i$, varying $a$ gives $T$ distinct last coordinates since $Y>1$. Thus every coefficient in $z$ vanishes on all the translated differences $y_i=l_i-l_{i-1}$.

Choose a nonzero one of these coefficients. When $n=1$ it is constant, a contradiction. Otherwise keep $l_{n-1}$ fixed. After substitution, the lexicographically leading monomial in $l_0,\ldots,l_{n-2}$ has the original leading exponents in $y_1,\ldots,y_{n-1}$ and leading coefficient unchanged up to sign. Indeed $l_0$ occurs only in the first difference. Take its top coefficient and proceed successively. But $l_{i-1}$ has $D_i$ possible values and the corresponding exponent is strictly below $D_i$, so applying the univariate root bound in this same order contradicts the nonzero leading coefficient.

**Degree count.** Embed $G$ projectively using all monomials of individual degrees at most $D_0,\ldots,D_{n-1},T$, including 1. This is an embedding on the chart with constant coordinate 1 and $z\ne0$. The degree of its closure is $(n+1)!N$, since the Hilbert function at degree $m$ counts the distinct products of $m$ monomials and equals
$$
                       (m T+1)\prod_{i=0}^{n-1}(m D_i+1).
$$
Indeed each exponent in this enlarged box can independently be split among $m$ factors. Degrees below refer to closures in this embedding. The equations defining each $V_j$ are hyperplane cuts, since translating preserves the individual degree bounds. The sum of the degrees of the distinct components of $V_j$ is at most $(n+1)!N$. At each cut, retain components contained in the hyperplane. Each other component gives pieces whose degrees sum to at most its former degree by [the projective hypersurface section theorem, I.7.7](https://www.therisingsea.org/notes/hartshorne1-7.pdf#page=9). Removing the boundary of the chart cannot create extra components.

If an irreducible set is invariant by additive translations from an $s$-dimensional space $H$, its degree is at least $D(H)$. Indeed the $s$ independent coordinates giving this product are algebraically independent on the set, by restricting to an orbit. Extend them to a transcendence basis from the coordinate functions. Counting the monomials on this basis in the same Hilbert function gives the lower bound. More explicitly, in dimension $d$ these monomials contribute at least $m^d D(H)$ to the function, so the degree is at least $d! D(H)$.

**Collisions.** By the line assertion $\dim V_0\le n$. Thus for some $1\le j\le n+1$ the dimensions of $V_{j-1}$ and $V_j$ agree. Take a top-dimensional irreducible component $X$ of $V_j$. All translates $X+w,\ w\in\Omega$, lie in $V_{j-1}$ and are components there by dimension.

Let $H$ be the space of additive translations preserving $X$, of dimension $s$. The stabilizer is closed, by testing containment under translation at every point of $X$, with equality by dimension. Its intersection with the additive factor is a vector space, by polynomial continuation along integer multiples. Also $e_0\notin H$, since $X\subset V_0$.

If two translates coincide, the additive difference of their shifts belongs to $H$. To check this, write their difference as $(v,\lambda)$ in the stabilizer, with $\lambda>0$ by (6). The assertion is immediate for $\lambda=1$ or $v=0$. Otherwise $(m v,\lambda^m)$ for $m\ge0$ are dense in $\mathbf C v\times\mathbf C^\times$ in the Zariski topology. A polynomial relation would give $\sum_i p_i(m)(\lambda^i)^m=0$. Divide by the largest exponential and let $m$ tend to infinity. Its coefficient polynomial must vanish identically, and one repeats. Hence $(v,1)$ belongs to the stabilizer.

By (10), at most $D(H)$ shifts produce any one translate. Each has degree at least $D(H)$, so
$$
                   |\Omega|\le (n+1)!N .
$$
This contradicts (8), proving Lemma 2.

## 6. The same minor at every prime

Choose a nonzero square minor of size $N$ from Lemma 2. Multiply each column by the positive denominator of its $z$ coordinate raised to $T$. The determinant $\mathcal D$ after clearing is a nonzero integer. The clearing factors are prime to $q$.

Write $g_i=\prod_{j=i}^{n-1}\lambda_j$ for $1\le i<n$. Then (5) and (6) imply
$$
           z\equiv Y^x\prod_{i=1}^{n-1}g_i^{y_i}\bmod q^b,\qquad
                   g_i\equiv1\bmod q^{s_i}.
$$
Indeed the exponent of $\lambda_j$ from the differences is $l_j-l_0$ for $j>0$. The remaining contribution comes from $Y^{k l_0}$.

Work modulo $q^b$ before clearing. For any $w\in\mathbf Z,\ v\ge0$, and $\alpha\equiv1\bmod q^s,\ s\ge1$, one has
$$
  \binom wv\alpha^w\equiv\sum_{l\ge0}
       \binom{v+l}{v}\alpha^v(\alpha-1)^l\binom{w}{v+l}
                                                \pmod{q^b}.     \tag{12}
$$
Indeed expand $\alpha^{w-v}$ by the binomial theorem and use $\binom wv\binom{w-v}l=\binom{v+l}v\binom w{v+l}$. This holds for negative arguments, since the binomial series has integer coefficients and $\alpha-1$ is nilpotent modulo $q^b$. Only $s l<b$ can contribute. Apply (12) to $Y^j$ in the $x$ coordinate with $s_0=1$, and $g_i^j$ in the other coordinates with $s=s_i$.

For each nonnegative index vector $\mathbf r=(r_0,\ldots,r_{n-1})$ form a common row and assign it a cost
$$
          \binom{x}{r_0}\prod_{i=1}^{n-1}\binom{y_i}{r_i},
                   \qquad c_{\mathbf r}
                     =\sum_{i=0}^{n-1}s_i(r_i+1-D_i)_+ .
$$
Here $v_+=\max(v,0)$. To reach index $r_i$ from a starting index below $D_i$, the increment in (12) is at least $(r_i+1-D_i)_+$. Thus the coefficient is divisible by $q^{c_{\mathbf r}}$ for $c_{\mathbf r}<b$, and zero modulo $q^b$ otherwise. Clearing the columns multiplies these common rows by the same column factors. Lift the combinations to integers respecting the divisibilities, writing each cleared row as such a combination plus an error row divisible by $q^b$.

In the multilinear expansion any nonzero term must use distinct indices among its common rows. Thus, relative to $b$ powers of $q$ per row, each common row saves at most $(b-c_{\mathbf r})_+$ and can save this at most once. This gives
$$
        \log_q|\mathcal D|\ge bN-\sum_{\mathbf r}(b-c_{\mathbf r})_+ .
                                                                  \tag{13}
$$
This divisibility argument works for composite $q$.

Partition the sum by $J'=\{i:r_i\ge D_i\}$. For $i\in J'$ the increments $d_i=r_i+1-D_i$ are positive. On the unit cube $\prod_{i\in J'}[d_i-1,d_i]$, the function $(b-\sum_{i\in J'}s_i t_i)_+$ is bounded below by its value at $(d_i)$. Its integral over the positive orthant equals the volume of a simplex in dimension $|J'|+1$, by including a final coordinate between 0 and that function value. We obtain
$$
   \sum_{\mathbf r}(b-c_{\mathbf r})_+
       \le\sum_{J'}\left(\prod_{i\notin J'}D_i\right)
                    \frac{b^{|J'|+1}}{(|J'|+1)!\prod_{i\in J'}s_i}.
$$
The empty set contributes exactly $b\prod_i D_i$. Split off the subsets containing index 0. Since $b/(s_i D_i)\le1$ for $i>0$, $b/D_0\le3.01 K$ and $T\ge9K$, (13) gives
$$
 \frac{\log_q|\mathcal D|}{bN}\ge
     1-\frac{1}{9K}\sum_{j=0}^{n-1}\frac{\binom{n-1}{j}}{(j+1)!}
       -\frac{3.01}{9}\sum_{j=0}^{n-1}\frac{\binom{n-1}{j}}{(j+2)!}
     >\begin{cases}0.69&n\le3,\\0.61&n=4.\end{cases}             \tag{14}
$$
Indeed $K>48$ and the two sums increase up to $13/6,7/8$ at $n=3$ and $73/24,17/15$ at $n=4$.

## 7. Ordinary size

We bound the absolute value of each term in the determinant expansion, using each row exactly once. For any integer $w$ and $0\le j\le D,\ D>0$,
$$
         \log\max(1,|\tbinom{w}{j}|)
                     \le D(1+\log(1+|w|/D)).
$$
Indeed $|\binom{w}{j}|\le\binom{|w|+D}{D}$, and $D!\ge(D/\exp(1))^D$.

On $\Omega(n+2)$ we have $|x|\le6(I+k L_0)$, with $I/U\le3.01/55$ and $L_0/U\le1/5$. Thus $1+|x|/U\le 2k$. For $1\le u<U$, use the preceding estimate with $D=u$. It gives
$$
    \log\max(1,|\tbinom xu|)\le
              u(1+K+\log 2)+u\log(U/u)\le u(1+K+\log 2)+U/2 ,
$$
using $\max_{0<t\le1}t\log(1/t)=1/\exp(1)$. Averaging over the equally frequent indices $0\le u<U$, the logarithmic cost per row in base $q$ is at most
$$
              \frac{U(K+3)}{2\log q}<0.257 b ,
$$
by $K>48$ and $\log q\ge\log2>0.69$. Also $|y_i|\le6(L_i+L_{i-1})\le b$. Each such factor costs at most
$$
                  \frac{1.001 b}{s_i}\frac{1+\log(1+s_i)}{\log 2}
                               <0.002 b
$$
by $s_i>8160$, $\log(8161)<10$ and monotonicity.

Write $z=P_z/Q_z$ in lowest terms with both integers positive. On $\Omega(n+2)$, since $\lambda_0=1$ whenever $l_0$ may be negative,
$$
       \log_q P_z\le\frac{(n+2)b}{C K},\qquad
       \log_q Q_z\le\frac{2}{\Delta}\frac{(n+2)b}{C K}.
$$
Indeed each denominator of $\lambda_i$ for $i>0$ divides $W_{i-1}$, of base-$q$ logarithm at most $2 S_{i-1}<2w_i/\Delta$. The numerator bound follows from the parameter inequality and the weights $w_i$. For the cleared power $P_z^j Q_z^{T-j}$, average the bounds over the equally frequent $0\le j<T$. The cost per row is at most
$$
         \frac T2\left(1+\frac4{\Delta}\right)
                 \frac{(n+2)b}{C K}<
              \begin{cases}0.412 b&n\le3,\\0.340 b&n=4.\end{cases}
$$
Here $T\le9.03K$ and $C$ is respectively 55 or 80.

Finally $N\le10 b^4$ by the degree bounds and $\log_q N<b/1000$ by (4). Expansion into $N!$ terms therefore yields
$$
        \frac{\log_q|\mathcal D|}{bN}
         \le 0.257+3\cdot0.002+0.001+
              \begin{cases}0.412&n\le3,\\0.340&n=4.\end{cases}
$$
This contradicts (14), proving Theorem 1.

## 8. Verification and scope

[FiveDigits.lean](../lean/FiveDigits.lean) checks the finite order deduction, logarithmic cutoff in (2), implications for the last group in (4), the four rank comparisons in (8), a counting step for collisions, the binomial row identity (12) in an arbitrary commutative ring with nilpotent difference from 1, the determinant divisibility in (13), the factorial sums and the last numerical comparison. In particular its determinant lemma uses a block matrix identity, valid over any integral domain. With $A,B$ the coefficient and common-row matrices, $E$ the error matrix, $P=\operatorname{diag}(q^{c_j})$ and $R=\operatorname{diag}(q^{b-c_j})$ for the retained indices, one has
$$
 q^{\sum_j(b-c_j)}\det(APB+q^b E)
          = q^{bN}\det\begin{pmatrix}R&B\\-A&E\end{pmatrix}.
$$
This follows by multiplying the upper rows of $\left(\begin{matrix}1&PB\\-A&q^b E\end{matrix}\right)$ by $R$ and factoring $q^b$ from the right block of columns. The grouping, geometric rank proof, counting integrals and size estimates remain written arguments.

[five_digits.py](../scripts/five_digits.py) checks the constants by exact rational arithmetic, the row expansions on 4,196 choices from genuine powers with units digit 1, and 360 cost sums both by enumeration and by convolution, comparing with the simplex integral. The small powers test the row formulas independently of the large-exponent inequalities.

This is a direct quantitative companion to [Note 108](108-interpolation-for-sparse-powers.md), which treats an arbitrary number of terms. The large exponent in this theorem is essential to its proof. For the benchmark expression $169\cdot29^{2b}+1=D Y^2$, the exponent on $Y$ is fixed and its coefficient varies.
