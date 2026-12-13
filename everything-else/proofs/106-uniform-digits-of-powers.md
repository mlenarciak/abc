# A uniform lower bound for the digits of a perfect power

**Abstract.** Fix an integer $q\ge2$. We give a determinant argument that forces at least a constant times $\log k/\log\log k$ nonzero base-$q$ digits in $Y^k$, uniformly over all positive integers $Y$ multiplicatively independent of $q$. The bound holds also for signed representations. We allow rational coefficients and quantify their cost. The proof uses a random walk, a zero estimate with separate degree bounds and a $p$-adic expansion in binomial polynomials. Passing from individual shifts to their successive differences allows the number of shifts to grow.

## 1. Statement

All logarithms are natural. Positive integers $Y,q\ge2$ are multiplicatively independent if $Y^a\ne q^b$ for all integers $a,b>0$.

**Theorem 1.** Fix $q\ge2$. There is a constant $C_q\ge2$ such that the following holds for every integer $k\ge2$. Suppose
$$
           dY^k=\sum_{i=1}^{L} c_i q^{m_i},\quad
           Y\ge2,\quad d\ge1,\quad L\ge1,\quad
           c_i\ne0,\quad m_i\in\mathbf Z,                       \tag{1}
$$
where all parameters are integers and $Y,q$ are multiplicatively independent. Put
$$
                  H=1+\log\max\left(d,\sum_i|c_i|\right),\qquad
       K=\max(1,\log(k/H)).
$$
Then
$$
                         k\le H C_q^L K^{(5/2)L+10}.                \tag{2}
$$
The exponents in (1) may repeat. For fixed $q,L$ this gives $k\ll_{q,L} H$, since a positive real $z$ satisfying $z\le C_q^L\max(1,\log z)^{(5/2)L+10}$ is bounded in terms of $q,L$.

**Corollary 2.** Uniformly in such $Y$, the number of nonzero base-$q$ digits and the least number of signed powers $\pm q^j,\ j\ge0$, summing to $Y^k$ are each at least
$$
           \left(\frac25-o_q(1)\right)
                                  \frac{\log k}{\log\log k}.
$$
Indeed in either representation $H\le1+\log((q-1)L)$. If $L\le\log k$, take logarithms of (2) and use $K\le\log k$ for $k\ge3$. Larger $L$ already suffice.

The independence assumption is necessary. Write $q=u^g$ with $u$ not a proper power. The dependent $Y$ are the $u^v$, $v>0$, by prime factorization. Each $Y^k$ then has one ordinary digit and bounded signed weight in base $q$.

The same digit bound holds for positive integers $N>1$ which are $k$-th powers in a fixed number field $K$, assuming $N,q$ multiplicatively independent. In fact if $z^k=N,\ z\in K$, taking norms shows that $k$ divides $[K:\mathbf Q]v_\ell(N)$ for every prime $\ell$. Hence $N$ is a $k/\gcd(k,[K:\mathbf Q])$-th power of a positive integer. This exponent is comparable to $k$ for the fixed field.

**Context.** For a fixed powered integer, Stewart obtained a lower bound of this order. See [Bugeaud, p. 1](https://arxiv.org/pdf/2608.23017#page=1) for the case $3^k$ in base 2. The present bound permits the powered integer to vary freely. In particular it bounds the possible exponents in
$$
              Y^k=1+q^a+q^b+q^c+q^d,\qquad 0<a<b<c<d,
$$
for each fixed $q$, since $Y$ is then coprime to $q$. Compare [Bennett, Bugeaud and Mignotte, §5, Remark 2](https://www.math.unistra.fr/~bugeaud/travaux/BBMshortDEF.pdf#page=10) and [Darsana, Nair and Rout, Theorem 1.2](https://arxiv.org/pdf/2610.08310#page=3), which discuss a restriction on the two middle exponents. We impose no such restriction. We make no priority claim. Our proof is independent of the fixed-exponent grid theorem.

**Plan.** Choose $p\mid q$. Truncations of (1) provide several rational units that are close to one at $p$. We construct an integer determinant with small entries in the ordinary absolute value. To prove nonvanishing, we sample random walks in a sublattice and bound incidences by cutting a projective variety with random hyperplanes. Modulo a high power of $p$ the rows lie in the span of fewer than half as many common rows. This forces more divisibility than the size bound permits.

## 2. A zero estimate with separate degree bounds

Use $G=\mathbf C^n\times\mathbf C^\times$, with addition in the first coordinates and multiplication in the last. Write $a_*=n+1$ for its dimension, where $n\ge1$. Let $D_0,\ldots,D_{n-1},T$ be positive integers. Give the additive variables weights $1/D_i$ and the last variable weight $1/T$.

**Lemma 3.** Let $\mu$ be a probability measure of finite support on $G$, with all last coordinates positive real numbers. Write
$$
           \Lambda=8\log(a_*+2),\quad R_*=3\exp(1)\Lambda,\quad
           m=32a_* .
$$
Suppose that for every subset $S$ of the support with $\mu(S)\ge1/2$ and each linear quotient $\pi:\mathbf C^n\to E$ of dimension $r\ge0$, there is a basis $\pi(e_i)$, $i\in R$, of $E$ selected from the standard coordinate images such that
$$
   \begin{split}
       \#\{\pi(x):(x,z)\in S\}&>
                     R_*^r \prod_{i\in R}D_i \quad (r>0),\\
       \#\{(\pi(x),z):(x,z)\in S\}&>
                       R_*^{r+1} T\prod_{i\in R}D_i .
   \end{split}   \tag{3}
$$
For $r=0$ the basis is empty and the second condition concerns only last coordinates. Let $\xi_1,\ldots,\xi_m$ be independent with law $\mu$. No nonzero polynomial of weighted degree at most 3 can vanish at $\xi_1+\cdots+\xi_m$ with probability at least $3/4$.

**Degree bounds.** Map $G$ to projective space by the monomials of weighted degree at most 3, including 1 and every variable. On the chart with first coordinate 1 we recover the variables, so $G$ embeds as an open set in its projective closure. Put $D_n=T$. The closure has degree at most
$$
                               3^{n+1}\prod_{i=0}^n D_i .
$$
Indeed its Hilbert function at degree $m$ counts distinct products of $m$ of the chosen monomials. Each product has weighted degree at most $3m$. The number of lattice points in this simplex is asymptotic to $(3m)^{n+1}\prod D_i/(n+1)!$, by enclosing its unit cubes in a simplex with an additive constant in the weight bound. Use the leading term of the Hilbert polynomial.

This degree also bounds the sum of degrees of the distinct components of any common zero set in $G$ of polynomials of weighted degree at most 3. Each equation is the restriction of an ambient hyperplane. Each cut retains a component contained in the hyperplane. The sum of the degrees of the pieces from any other component is at most its former degree by [the projective hypersurface section theorem, I.7.7](https://www.therisingsea.org/notes/hartshorne1-7.pdf#page=9). Restricting to the open set and omitting redundant pieces cannot increase this sum. Degrees in $G$ are always computed by taking closures.

If a component of dimension $d$ projects dominantly onto the coordinates with indices in $J$, its degree is at least $3^{|J|}\prod_{i\in J} D_i$. Indeed those coordinate functions are algebraically independent. Extend them to a transcendence basis chosen from all $n+1$ coordinate functions, indexed by $B\supseteq J$. Monomials on $B$ of weighted degree at most $3(m-d)$ are independent upon restriction. All occur as products of $m$ of the chosen monomials. Split the exponent in each variable $i\in B$ into blocks of size $3D_i$ and a possible shorter remainder. At most $m-d$ full blocks are used, with at most $d$ remainders. Pad by 1. Counting points in this smaller simplex and comparing Hilbert polynomials gives degree at least $3^d\prod_{i\in B}D_i$, as claimed. All these degree computations take $m\to\infty$ for the fixed embedding.

**Incidence bound.** Suppose a nonzero polynomial as in the lemma has zero set $D$ in $G$ and the vanishing probability is at least $3/4$. For any nonempty irreducible closed $C\subseteq G$, put
$$
 \begin{split}
      p_j(C)&=\Pr(C+\xi_1+\cdots+\xi_j\subseteq D),\\
      a_d&=\frac{d}{8a_*}+\frac1\Lambda\sum_{l=1}^d\frac1l,\qquad
      M_j=\max_C\{p_j(C)-a_{\operatorname{codim} C}\}.
 \end{split}
$$
Empty sums are zero. The maxima exist because the measure has finite support. We have $a_{a_*}\le3/8$ by the harmonic sum bound $1+\log a_*\le2\log(a_*+2)$. Thus $M_m\ge3/8$ by using the identity point. The $M_j$ are nonincreasing by averaging over the last shift, and $M_0\le1$. Take $j\ge1$ with $M_{j-1}-M_j\le1/(32a_*)$.

Take a maximizing $C$ at $j$, of codimension $d\ge1$, since $p_j(G)=0$. The nonnegative variable $M_{j-1}-p_{j-1}(C+\xi_j)+a_d$ has expectation at most $1/(32a_*)$. On some subset $S$ of the support of mass at least $1/2$ it is at most $1/(16a_*)$. For $C'=C+s,\ s\in S$, and any irreducible closed $Y\supsetneq C'$ of codimension $u<d$, it follows that
$$
        p_{j-1}(C')-p_{j-1}(Y)
            \ge a_d-a_u-\frac{1}{16a_*}\ \ge\ \frac{d-u}{d\Lambda}.
$$
Independently sample $d$ translates $D-\eta$, each with $\eta$ distributed as a sum of $j-1$ increments. These are hyperplane sections because translation preserves the weighted degree bound. Starting at $G$, follow all components of the successive cuts, retaining each contained component unchanged and keeping duplicate branches. The sum of the degrees over all final branches is bounded by the degree of the closure of $G$, by the section argument above.

For fixed $C'$ try to follow just one branch containing it. From $Y\supsetneq C'$ the probability that the next section contains $C'$ and does not contain $Y$ equals the difference of probabilities just bounded. On success choose one component of the proper cut containing $C'$, by a fixed rule. The codimension increases by one by the hypersurface dimension theorem. After $d$ successes this branch is $C'$. The probability of success throughout is at least
$$
              \frac{d!}{(d\Lambda)^d}\ge(\exp(1)\Lambda)^{-d}.
$$
Taking expectations of the sum of degrees over all branches, counting each distinct $C'$ reached at least once, proves
$$
         \sum_{\text{distinct }C+s,\ s\in S}\deg(C+s)
            \ \le\ (\exp(1)\Lambda)^d \deg(\overline G).
$$
This needs no independence between the events for different $C'$. The linear term in $a_d$ permits $m=O(n)$ steps. The harmonic term supplies the factorial in the success probability.

**Translates.** Let $W$ be the subspace of additive directions preserving $C$ under all translations along them. If $C+(x,z)=C$ with $z>0$, then $x\in W$. For $z=1$, integer multiples suffice by polynomial continuation. For $z\ne1$ and $x\ne0$, the points $(m x,z^m)$ for $m\ge0$ are Zariski dense in $\mathbf C x\times\mathbf C^\times$. Indeed a polynomial relation gives $\sum_l p_l(m)z^{lm}=0$ with polynomial coefficients in $m$. Divide by the largest exponential and iterate to see each coefficient is zero. In particular for $z\ne1$ the stabilizer contains the entire multiplicative factor, also when $x=0$ by density of the powers of $z$. The stabilizer is closed since it is defined by $c+g\in C$ for every $c\in C$, containment implying equality by irreducibility and dimension.

Take $\pi$ modulo $W$ and use (3) for the subset $S$ above. Write $r$ for the quotient dimension. The basis condition implies that $W$ maps isomorphically to the $n-r$ coordinates outside $R$. Each translate projects onto those coordinates by its invariance under $W$. Thus $d\le r+1$, and the degree bounds and incidence bound give at most
$$
           (3\exp(1)\Lambda)^{r+1} T\prod_{i\in R}D_i
$$
distinct translates. If the stabilizer does not contain the multiplicative factor, distinct pairs $(\pi(x),z)$ give distinct translates, contradicting (3). If it does contain that factor, the components also project dominantly onto the same coordinates together with the last coordinate. Now $1\le d\le r$, and the degree lower bound gains a factor of $3T$. Thus there are at most $(3\exp(1)\Lambda)^r\prod_{i\in R}D_i$ translates. Distinct additive images give distinct translates, again contradicting (3). This proves Lemma 3.

## 3. Removing the primes of the base

Fix a constant $C'_q\ge2$ large enough for (5) below and a prime $p\mid q$. Put $P=\log K,\ \Delta=K^{5/2},\ M=H(C'_q)^L$, and when $P>0$ put $J=\lfloor K/P\rfloor,\ R_0=p^J$. We show that
$$
         K=\log(k/H),\qquad M R_0\Delta^L K^{10}<k,\qquad
                   L\le K/(2P)                                \tag{4}
$$
is impossible for all sufficiently large $K$ depending only on $q$. This suffices. Failure of (2) with $C_q\ge C'_q p^4$ forces $K>\log C_q$ and gives the last bound of (4) by taking logarithms. For $L\ge K/(4P)$ the extra factor $p^{4L}$ covers $R_0$, giving the middle bound. For $L<K/(4P)$, the logarithm of $M R_0\Delta^L K^{10}/H$ is at most $5K/8+o_q(K)$, again giving the middle bound. We can choose $\log C_q$ beyond the required threshold.

All implied constants below may depend on $q$ alone. Combine equal exponents, remove vanishing subsums and divide out the least power $q^m$ left. Thus
$$
       dY^k=q^m F,\qquad F=\sum_{i=0}^t c'_i q^{a_i},
        \quad 0=a_0<a_1<\cdots<a_t=B,\quad t+1\le L .
$$
The case $t=0$ means $B=0$. All partial sums are nonzero and $\sum |c'_i|\le e^H$.

For every prime $p\mid q$,
$$
                     u_p=v_p(F)\le M,\qquad \sum_{p\mid q}u_p\log p\le M-H                   \tag{5}
$$
for a sufficiently large choice of $C'_q$. In fact the valuation of the first term is at most $H/\log2$. If the next exponent times $v_p(q)$ exceeds the valuation $w$ of the current partial sum, that valuation is final. Otherwise the next exponent is at most $w$, and the new partial sum has absolute value at most $e^H q^w$. Its valuation is at most $(H+w\log q)/\log2$. Iteration proves (5).

Let $Y_0,d_0$ be obtained by removing all prime factors of $q$ from $Y,d$, respectively. Then
$$
           F=C Y_0^k,\qquad C=d_0\prod_{p\mid q} p^{u_p}.
$$
By (5), $\log C\le M$. If $Y_0=1$, write $e_p=v_p(q),\ n_p=v_p(Y)$. From
$$
                  k n_p=m e_p+u_p-v_p(d)
$$
we get $k(e_{p'}n_p-e_p n_{p'})=O_q(M)$ for any two primes of $q$. Thus the integer in parentheses vanishes for large $K$. The vectors are proportional, which contradicts multiplicative independence. This includes the case of only one prime dividing $q$.

Hence $A=\log Y_0\ge\log2$, and
$$
                             B\asymp_q kA .                     \tag{6}
$$
Indeed $F\le e^H q^B$ gives the lower bound. For the upper bound put $D=\lceil (H+\log 2)/\log q\rceil+1$. Take the terminal block starting from $B$ and moving down as long as successive exponent gaps are at most $D$. Its sum is a nonzero integer multiple of $q^{B'}$ for $B'\ge B-LD$ the least exponent in this block. All remaining terms together have absolute value at most $e^H q^{B'-D}\le q^{B'}/2$. Thus $F\ge q^{B-LD}/2$, while $\log F\le M+kA$. Since $LD=O_q(LH)=o(k)$, (6) follows. In particular $t\ge1$.

## 4. Grouping the exponents

Start with the increasing list
$$
                    M,\quad a_i\ \text{with }a_i>M.
$$
Place a break between successive entries exactly when their ratio, larger over smaller, exceeds $\Delta$. Number the groups $0,\ldots,h+1$, writing $s_i,S_i$ for the least and greatest entries in group $i$. There are at least two groups by (4) and (6), since $B>M \Delta^L$. Include all terms with $a_i\le M$ in group zero, keeping $s_0=M$. Set $b=s_{h+1}$ and write $\rho_i=S_i/s_i$. Then
$$
 \begin{split}
         &s_{i+1}>\Delta S_i,\qquad
          \frac B b\prod_{i=0}^{h}\rho_i\le \Delta^{t-h-1},\\
        &b/A\gg_q k/\Delta^L>M R_0 K^{10},\qquad h+1\le t\le L-1.
 \end{split}                                                     \tag{7}
$$
The product bound counts each unbroken adjacent ratio once. The list has at most $t$ adjacent pairs and exactly $h+1$ breaks.

Write $W_i$ for the numerical sum of groups zero through $i$, divided by $C$, for $0\le i\le h$. Define $\beta=W_0,\ \gamma_i=W_i/W_{i-1}$ for $1\le i\le h$. Each $W_i$ is a $p$-unit because the omitted exponents start above $u_p$. More precisely
$$
         v_p(Y_0^k-\beta\textstyle\prod_i\gamma_i)\ge b/2,\qquad
               v_p(\gamma_i-1)\ge s_i/2 .                      \tag{8}
$$
Here and below the product is over $1\le i\le h$. In fact division by $C$ costs $u_p\le M$ in each difference, and $s_1>\Delta M$. For the logarithmic height $h_{\mathbf Q}(a/d)=\log\max(|a|,|d|)$ in lowest terms, one has
$$
                    h_{\mathbf Q}(\beta)\ll_q S_0,\qquad
                    h_{\mathbf Q}(\gamma_i)\ll_q S_i,           \tag{9}
$$
by the bounds on the coefficients, $\log C$ and the exponents in each partial sum. Empty intermediate lists, with $h=0$, are allowed.

## 5. The evaluation matrix

Set $n=h+1$ and take
$$
  \begin{split}
    U&=\lfloor b/(KP^{1/16})\rfloor,\quad
    V=bK/P,\quad
    T=\lfloor P^{9/8}\rfloor,\\
    D_0&=U,\qquad D_i=\lceil V/s_i\rceil\quad(1\le i\le h).
  \end{split}
$$
All these quantities tend to infinity uniformly by (4) and (7). Take all integral $a,l_0,\ldots,l_h$ satisfying
$$
           a+k l_0\equiv0\pmod{R_0},\qquad
           A |a|+\sum_{i=0}^h S_i |l_i|\le b/P^{6/5}.
$$
With $e=2(p-1)$ form points of $G$ with coordinates
$$
 \begin{split}
         x&=(a+k l_0)/R_0,\qquad y_i=l_i-l_{i-1}\quad(1\le i\le h),\\
         z&=\left(Y_0^a\beta^{l_0}\prod_i\gamma_i^{l_i}\right)^e .
 \end{split}                                                     \tag{10}
$$
The even power makes $z>0$. The formula defines a homomorphism on the entire sublattice specified by the congruence. Restricting to this sublattice raises a valuation in §7. The matrix has one column for each point and rows
$$
     \binom{x}{u}\prod_i\binom{y_i}{v_i}\,z^j,\qquad
                   0\le u<U,\quad \sum_i s_i v_i<V,\quad 0\le j<T.
                                                                    \tag{11}
$$
All indices are nonnegative integers. Write $C(W)$ for the number of such $h$-tuples $\mathbf v$ with $\sum_i s_i v_i<W$, and $N=U T C(V)$ for the number of rows. Generalized binomial polynomials have integer values at all integers, positive or negative. The polynomials in (11) are independent since their leading monomials are distinct. Their weighted degrees for Lemma 3 are at most 3 since $\sum_i v_i/D_i\le\sum_i s_i v_i/V<1$.

**Lemma 4.** The matrix has rank $N$ over $\mathbf Q$.

**Proof.** We construct a measure for Lemma 3. Set
$$
     Z=K^{3/2}/P^{1/4},\qquad I=\frac{b}{A Z R_0},\qquad
     L_i=\frac{b}{S_i Z}\quad(0\le i\le h).
$$
Here $L_i\ge L_h>\Delta/Z$, and $I\gg_q k b/(B Z R_0)\gg_q K^{10}/Z$ by (6) and (7). Choose independent uniform integers $v,l_0,\ldots,l_h$ in the centered intervals $|v|\le I,\ |l_i|\le L_i$. Choose representatives $\tau(l_0)\equiv-k l_0\bmod R_0$ with $|\tau(l_0)|\le R_0/2$ and $\tau(-l_0)=-\tau(l_0)$, using opposite signs at midpoint ties. Put $a=R_0v+\tau(l_0)$. Thus $|a|\le2b/(AZ)$ and the possible $a$ lie in an interval of length less than $k$ by (6). Take $\mu$ to be the law of (10) at these parameters.

Sum $m=32(n+1)$ independent increments. For each of the $n+1$ index coordinates the expected absolute displacement is at most $\sqrt m$ times the corresponding single-step bound. Indeed each coordinate is centered and we can use its second moment. By (4) and (7) the expectation of $A |a|+\sum S_i|l_i|$ at the endpoint is therefore
$$
                O\left((n+1)^{3/2}b/Z\right)=O(b/P^{5/4}).
$$
Markov's inequality puts the endpoint in the matrix with probability at least $3/4$ for large $K$. The use of a total height constraint avoids a separate tail estimate for each coordinate.

Every $S$ of mass at least $1/2$ pulls back to at least half the independent parameter box. For (3), use $R_*=O(P)$. For sufficiently large $K$, we have
$$
 \begin{split}
     & I\ge k b/(B K^3 R_0),\qquad I>2 R_*T,\\
     & \frac{L_{i-1}}{D_i}\ge
                    \frac{\Delta P}{2Z K}=\frac{P^{5/4}}2
                                              \quad(1\le i\le h),\\
     & \frac{L_i}{2 R_* D_i}\ge\frac{1}{\Delta\rho_i}
                   \quad(1\le i\le h),\qquad
       \frac{L_0}{2 R_* U}\ge\frac{1}{\Delta M\rho_0}.
 \end{split}                                                     \tag{12}
$$
Indeed $D_i\le 2 b K/(P s_i)$ for $i>0$, $S_0=M\rho_0$, and $R_* Z K/P=o(\Delta)$.

For a linear quotient of dimension $r\ge0$, put $w_0=\pi(e_0)/R_0,\ w_i=\pi(e_i)$ for $1\le i\le h$, and $w_{h+1}=0$. The additive image is
$$
           a w_0+l_0(k w_0-w_1)
                    +\sum_{i=1}^{h} l_i(w_i-w_{i+1}).           \tag{13}
$$
If $w_0=0$, choose the basis greedily among $w_1,\ldots,w_h$ in that order. For the selected indices $i\in R$, the vectors $w_{i-1}-w_i$ are independent by triangularity with respect to the selected basis. Fix all parameters except $v$ and the $l_{i-1}$ for $i\in R$, retaining density at least $1/2$ by averaging. This gives at least $\tfrac12\prod_{i\in R} L_{i-1}$ additive images. Distinct $v$ at fixed $l_i$'s give distinct last coordinates since $Y_0>1$, supplying at least $\tfrac12 I\prod_{i\in R} L_{i-1}$ paired images. Both required bounds follow from (12), also for $r=0$.

If $w_0\ne0$, choose the basis in order $w_h,w_{h-1},\ldots,w_0$. Put
$$
          f=\max\{i: w_0\in\operatorname{span}(w_i,\ldots,w_h)\}.
$$
Thus $f\in R$, and $0\in R$ only when $f=0$. Change integer parameters by putting $c=l_f,\ u_i=l_i-c$ for $i<f$, and $u_i=l_i$ for $i>f$. The shift $c$ contributes $c(k w_0-w_{f+1})$ by telescoping in (13).

Fix the $u_i$ with $i\notin R$. All remaining choices give distinct additive images. Indeed for selected $i<f$, the vectors $w_i-w_{i+1}$ are independent modulo $\operatorname{span}(w_f,\ldots,w_h)$ by reverse triangularity. Thus a collision first forces equality of the $u_i$ for $i<f$. Modulo $\operatorname{span}(w_{f+1},\ldots,w_h)$, it then forces equality of $a+k c$ because $w_0$ survives. Since the $a$-interval has length less than $k$, this determines both $a,c$. Reverse triangularity now determines the remaining $u_i$. All $l_i$ are recovered, so $a$ also determines $v$.

Each omitted $u_i$ takes at most twice as many values as the original $l_i$, since $L_i\ge L_f$ for $i<f$. The number of additive images on the retained half of the box is therefore at least $2^{-(n-r)-1} I\prod_{i\in R}L_i$. Dividing by $R_*^r\prod_{i\in R}D_i$, (7) and (12) give the lower bound
$$
   \frac{I}{2^{n-r+1}\Delta^r M\prod_{i=0}^h\rho_i}
        \ \ge\ \frac{k}{2 M R_0 K^3\Delta^t}
                    \left(\frac{\Delta}{2}\right)^{n-r}> R_*T
$$
by (4). This proves both inequalities in (3). Lemma 3 excludes any nonzero polynomial relation between the rows, proving Lemma 4.

## 6. Size of a nonzero minor

Choose a nonzero $N$-rowed square minor $\mathcal D$ from Lemma 4. For an integer $w$ and $0\le j<D$,
$$
             \log\max(1,|\tbinom{w}{j}|)
             \ll D(1+\log(1+|w|/D)).
$$
Indeed the absolute value is at most $\binom{|w|+D}{D}$, and $D!\ge(D/e_{\rm nat})^D$, with $e_{\rm nat}=\exp(1)$. The logarithmic cost from the $x$ factor of (11) is therefore
$$
       O\big(U(1+\log(1+b(A^{-1}+k/S_0)/U))\big)=O(b/P^{1/16}),
$$
since $A\ge\log 2$ and $k/S_0\le k/H=\exp K$. For $y_i$ it is at most
$$
           O\left(\frac{b K}{P s_i}(1+\log(1+s_i))\right)
                                                     =O(b/K^{3/2}),
$$
since $|y_i|\le2b$, $D_i\asymp bK/(P s_i)$ and $s_i>K^{5/2}$. These bounds hold even if $\log Y_0$ is arbitrarily large compared with $k$. There are fewer than $K$ of the $y$ factors.

For each column multiply by the positive denominator of $z$ raised to the power $T$. This is a $p$-unit. By (9), the logarithmic size of the resulting integer multiple of $z^j$ is at most
$$
    T h_{\mathbf Q}(z)\ll_q T\left(|a|A+\sum_{i=0}^h |l_i| S_i\right)
                                          =O_q(b/P^{3/40}).
$$
Here logarithmic size means the logarithm of the maximum of 1 and the absolute value. Let $Q$ be the product of these clearing factors over the columns. The nonzero integer $Q\mathcal D$ satisfies
$$
             \log |Q\mathcal D|\ll_q N(\log N+b/P^{1/16})=o_q(N b).    \tag{14}
$$
Indeed $\log N=O(K\log(b K))=o(b)$ by (4) and (7).

## 7. Divisibility of the same minor

Set $\alpha=Y_0^{e R_0}$ and $g_i=(\prod_{r=i}^h\gamma_r)^e$ for $1\le i\le h$. By (8) and the difference coordinates of (10),
$$
 \begin{split}
   z&\equiv\alpha^x\prod_i g_i^{y_i}
                           \pmod{p^{\lfloor b/2\rfloor}},\\
   v_p(\alpha-1)&\ge1+J,\qquad v_p(g_i-1)\ge s_i/2 .
 \end{split}                                                     \tag{15}
$$
Indeed the exponent of $\gamma_r$ before taking the $e$-th power in the product on the right is $l_r-l_0$. Substitute $Y_0^k\equiv\beta\prod\gamma_i$ using $R_0x=a+k l_0$. Negative powers are allowed since all bases are units. The first valuation follows from Fermat's theorem and raising to the $p$-th power $J$ times, and the second from $s_r\ge s_i$ for $r\ge i$.

Work with rows restricted to the columns of the minor. By (15) each row of (11) agrees modulo $p^{\lfloor b/2\rfloor}$ with a $p$-adically integral combination of rows
$$
                  \binom{x}{r_0}\prod_i\binom{y_i}{r_i},
                                    \qquad r_i\ge0 ,             \tag{16}
$$
with coefficients of valuation at least
$$
                    (1+J)(r_0-u)_+ +\sum_{i=1}^h
                             (s_i/2)(r_i-v_i)_+ .               \tag{17}
$$
To see this, expand $(\alpha^j)^x$ and $(g_i^j)^{y_i}$ in powers of $\alpha^j-1,g_i^j-1$. These binomial series converge even for negative arguments. Products of two binomial polynomials of indices $v,l$ are integer combinations of binomial polynomials of indices at most $v+l$, by finite differences. Thus for index $r_i$ the expansion must use $l\ge(r_i-v_i)_+$, proving (17). One can truncate the series at any fixed precision before multiplying.

Put $m_*=\lfloor b/4\rfloor$. Modulo $p^{m_*}$ it suffices to retain the common set of rows (16) with
$$
                        r_0<U+\lceil bP/K\rceil,\qquad \sum_i s_i r_i<V+b.
$$
Indeed a shift costing less than $m_*$ in (17) raises the weighted sum by less than $2m_*$ and the first index by less than $m_* /(1+J)\le bP/K$. Counting by unit cubes in the weighted simplex gives
$$
         \frac{W^h}{h!\prod_i s_i}\le C(W)\le
                      \frac{(W+\sum_i s_i)^h}{h!\prod_i s_i}.
$$
The case $h=0$ has $C(W)=1$ for $W>0$. Since $\sum_i s_i\le h b/\Delta=o(b)$, the number of retained rows, divided by $N$, is at most
$$
     \frac{U+\lceil bP/K\rceil}{U T}\frac{C(V+b)}{C(V)}
          \ll P^{-1/16}(1+O(P/K))^h=O(P^{-1/16})=o(1).
$$
Here $h\le K/(2P)$. It is important in (17) to charge only the positive increases of the individual indices. The weighted simplex itself has radius $V$, which is much larger than $b$.

Each row of $\mathcal D$ is now the sum of an integral combination over $\mathbf Z_p$ of fewer than $N/2$ common rows and an error row divisible by $p^{m_*}$. In every nonzero term of the multilinear expansion at least $N/2$ error rows must occur, by linear dependence of any larger collection of the common parts. Since $Q$ is a $p$-unit,
$$
                 v_p(Q\mathcal D)\ge m_* N/2 .
$$
This contradicts (14), proving Theorem 1.

The proof bounds the exponent of an actual power. In the application $1+169\cdot29^{2b}=D Y^2$ the exponent 2 is fixed. Estimate (2) gives no lower bound of the required size for the moving squarefree kernel $D$.

## 8. Verification and scope

[UniformDigits.lean](../lean/UniformDigits.lean) proves a block determinant identity over any commutative ring and the divisibility $p^{m(N-r)}\mid\det(AB+p^m E)$ over an integral domain when the inner dimension of the product is $r\le N$ and $p\ne0$. It also checks the incidence penalty inequality, triangular recovery given separating additive maps, uniqueness at the signed pivot, both telescoping identities and the weighted index enlargement. The zero estimate, construction of the minor, height and asymptotic comparisons, and Theorem 1 as a whole are written arguments.

[uniform_digits.py](../scripts/uniform_digits.py) checks 5,455 penalty comparisons, 500 weighted simplex counts and 935 projection tests, including 41,974 points in restricted dense projections. It constructs 11 exact nonzero minors of sizes 20 to 60 over signed grids, clears their denominators column by column and tests their valuations at 2 or 3. Five examples impose a nontrivial residue condition. The tests use small synthetic units satisfying specified congruences. They check finite steps of the proof and do not estimate the threshold in (2).
