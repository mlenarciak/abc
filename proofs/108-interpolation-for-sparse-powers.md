# Interpolation and a uniform bound for sparse powers

**Abstract.** For a fixed integer base $q\ge2$, we bound the exponent of an integral perfect power representable by $L$ powers of $q$ with prescribed rational coefficients. For coefficients of logarithmic height at most $H$, the bound is $H(C_q L^2\log(2L))^L$ with $H\ge1$. It implies a lower bound with leading constant $1/2$ on the scale $\log k/\log\log k$ for the nonzero digits of $Y^k$, uniformly in $Y$ multiplicatively independent of $q$. If $Y\equiv1\bmod q$, a variant gives a bound uniform in the base as well. In particular we bound the exponent in the five-term equation with the coprimality hypothesis of Darsana, Nair and Rout and no condition on the relative exponents. The key step proves interpolation on a grid with a congruence and successive differences. A dimension estimate and a degeneration of translates allow us to delete several coordinates while preserving the form of the grid.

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
             k\le H\left(\frac{C_q K^2}{\max(1,\log K)}\right)^L .
                                                                    \tag{2}
$$
In particular, after increasing $C_q$,
$$
                       k\le H(C_q L^2\log(2L))^L .              \tag{3}
$$
Indeed $K\le L(\log C_q+2\log K)$ for $K>1$, which gives $K=O_q(L\log(2L))$ by monotonicity of $K/(\log C_q+2\log K)$ for large $K$. Substitute this in (2), where $K^2/\log K$ is increasing for $K\ge3$. The exponents in (1) may repeat. If the reduced numerators and denominators of $c_i/d$ have logarithms at most $H'\ge1$, taking the product of those denominators for $d$ allows $H=O(LH')$ in (3). The factor $O(L)$ is absorbed into the constant to the power $L$.

**Corollary 2.** Uniformly in such $Y$, the number of nonzero base-$q$ digits and the least number of signed powers $\pm q^j,\ j\ge0$, summing to $Y^k$ are each at least
$$
           \left(\frac12-o_q(1)\right)
                                  \frac{\log k}{\log\log k}.
$$
Indeed in either representation $H\le1+\log((q-1)L)$. If $L\le\log k$, take logarithms of (3) and use $\log L\le\log\log k$. Larger $L$ already suffice.

The independence assumption is necessary. Write $q=u^g$ with $u$ not a proper power. The dependent $Y$ are the $u^v$, $v>0$, by prime factorization. Each $Y^k$ then has one ordinary digit and bounded signed weight in base $q$.

The same digit bound holds for positive integers $N>1$ which are $k$-th powers in a fixed number field $K$, assuming $N,q$ multiplicatively independent. In fact if $z^k=N,\ z\in K$, taking norms shows that $k$ divides $[K:\mathbf Q]v_\ell(N)$ for every prime $\ell$. Hence $N$ is a $k/\gcd(k,[K:\mathbf Q])$-th power of a positive integer. This exponent is comparable to $k$ for the fixed field.

**Context.** For a fixed powered integer, Stewart obtained a lower bound of this order. See [Bugeaud, p. 1](https://arxiv.org/pdf/2608.23017#page=1) for the case $3^k$ in base 2. The present bound permits the powered integer to vary freely. In particular it bounds the possible exponents in
$$
              Y^k=1+q^a+q^b+q^c+q^d,\qquad 0<a<b<c<d,
$$
for each fixed $q$, since $Y$ is then coprime to $q$. Compare [Bennett, Bugeaud and Mignotte, §5, Remark 2](https://www.math.unistra.fr/~bugeaud/travaux/BBMshortDEF.pdf#page=10) and [Darsana, Nair and Rout, Theorem 1.2](https://arxiv.org/pdf/2610.08310#page=3), which discuss a restriction on the two middle exponents. The [concluding remark in §5 of the latter paper](https://arxiv.org/pdf/2610.08310#page=16) asks about removing that restriction. We do remove it for any given base, with no coprimality condition on $k$. Moreover §11 gives an absolute effective bound under their hypothesis $\gcd(k,\varphi(q))=1$, without imposing their ratio condition. We make no priority claim. Our proof is independent of the fixed-exponent grid theorem.

**Plan.** Choose $p\mid q$. Truncations of (1) give rational units close to one at $p$. We construct an integer determinant with small entries in the ordinary absolute value. Modulo a high power of $p$ the rows lie in the span of fewer than half as many common rows, forcing more divisibility than the size bound permits. We prove that the matrix has full rank by induction on the number of scales. We first find an irreducible variety of positive dimension on many translates of which a putative relation must vanish. Specialization at infinity turns these translates into additive directions of invariance. Removing the redundant coordinates gives a shorter list of scales and preserves enough of the grid to repeat the argument.

## 2. Degrees and translations

Let $G=\mathbf C^n\times\mathbf C^\times$, with addition in the first coordinates and multiplication in the last, written additively as a group. Use positive integral degree bounds $D_0,\ldots,D_{n-1},T$ and assign variables the weights $1/D_0,\ldots,1/D_{n-1},1/T$. A monomial has weight the sum of its exponents times their weights. Weighted degree means the greatest weight present. Translation preserves the space of polynomials of weighted degree at most 3. The same conventions apply on the additive factor alone.

**Degree bounds.** Map $G$ to projective space by the monomials of weighted degree at most 3, including 1 and every variable. On the chart with first coordinate 1 we recover the variables, so $G$ embeds as an open set in its projective closure. Put $D_n=T$. The closure has degree at most
$$
                               3^{n+1}\prod_{i=0}^n D_i .
$$
Indeed its Hilbert function at degree $m$ counts distinct products of $m$ of the chosen monomials. Each product has weighted degree at most $3m$. The number of lattice points in this simplex is asymptotic to $(3m)^{n+1}\prod D_i/(n+1)!$, by enclosing its unit cubes in a simplex with an additive constant in the weight bound. Use the leading term of the Hilbert polynomial.

This degree also bounds the sum of degrees of the distinct components of any common zero set in $G$ of polynomials of weighted degree at most 3. Each equation is the restriction of an ambient hyperplane. Each cut retains a component contained in the hyperplane. The sum of the degrees of the pieces from any other component is at most its former degree by [the projective hypersurface section theorem, I.7.7](https://www.therisingsea.org/notes/hartshorne1-7.pdf#page=9). Restricting to the open set and omitting redundant pieces cannot increase this sum. Degrees in $G$ are always computed by taking closures.

If a component of dimension $d$ projects dominantly onto the coordinates with indices in $J$, its degree is at least $3^{|J|}\prod_{i\in J} D_i$. Indeed those coordinate functions are algebraically independent. Extend them to a transcendence basis chosen from all $n+1$ coordinate functions, indexed by $B\supseteq J$. Monomials on $B$ of weighted degree at most $3(m-d)$ are independent upon restriction. All occur as products of $m$ of the chosen monomials. Split the exponent in each variable $i\in B$ into blocks of size $3D_i$ and a possible shorter remainder. At most $m-d$ full blocks are used, with at most $d$ remainders. Pad by 1. Counting points in this smaller simplex and comparing Hilbert polynomials gives degree at least $3^d\prod_{i\in B}D_i$, as claimed. All these degree computations take $m\to\infty$ for the fixed embedding.

More generally a proper cut of an irreducible variety by a homogeneous equation of degree $m$ in the embedding gives components of codimension one whose degrees sum to at most $m$ times the previous degree. Indeed on the homogeneous coordinate ring the Hilbert function of the quotient is the difference of the original function at arguments $t,t-m$, by injectivity of multiplication by the equation. Reduction can only decrease this function. The components have codimension one by the principal ideal theorem, and their intersections have lower dimension, so their degrees add in the leading term.

Let $H'$ be an affine subspace of dimension $a$ in the additive space. Write $D(H')$ for the largest product of $D_i$ over sets of $a$ independent coordinate functions on the direction space, with empty product 1. Then
$$
        \deg(H'\times\mathbf C^\times)\le3^{a+1} T D(H').
$$
Choose the independent coordinates greedily in decreasing order of $D_i$. Express every skipped coordinate as an affine function of previously chosen ones. Weighted degree cannot increase, so the upper Hilbert function bound applies using just these coordinates. Conversely a variety invariant under the additive directions of $H'$ has degree at least $3^a D(H')$ by the lower bound above.

We also use that the closure of the additive projection of an irreducible variety has degree at most the original degree. The additive embedding uses a subset of the full monomials. Intersect the image closure with as many generic hyperplanes as its dimension. Its degree many distinct intersection points are in the image since the image contains a dense open subset. Pull back these hyperplanes. Each intersection point requires at least one separate component in the resulting cut, whose total degree is bounded by the initial degree.

**Lemma 3.** Suppose a nonzero polynomial $F$ vanishes on $S+Y$, for $S\subset G$ finite and $Y\subset G$ irreducible of dimension $l\ge1$. There is a nonzero polynomial of no greater weighted degree vanishing on $S$ and invariant under a space of additive translations of dimension at least $l-1$. Independence of the last variable, if present, is preserved.

**Proof.** Write $y,z$ for the additive and multiplicative coordinates of $Y$. Choose $a$ algebraically independent additive coordinates forming a transcendence basis of the additive projection, then add $z$ if necessary to give a transcendence basis of $\mathbf C(Y)$. Thus $a\ge l-1$. When $a=0$ a single translate suffices. Otherwise send the selected additive coordinates to $u_1/t,\ldots,u_a/t$ for independent variables $u_i,t$. If $z$ is selected, send it to an additional independent variable. Let $E$ be the algebraic closure of the rational function field in all these variables except $t$, over $\mathbf C$. By [the Newton–Puiseux theorem, Gorinov, Howard, Johnson and McNulty, Theorem 13](https://armj.math.stonybrook.edu/pdf-Springer-final/020-0147.pdf#page=12), the embedding extends to $\mathbf C(Y)$ with all coordinates in one $E((t^{1/d}))$. Give $t$ valuation 1.

Normalize the translated polynomial
$$
                       P(X,Z)=t^b F(X+y,Z z)
$$
by choosing $b\in\mathbf Q$ so that its least coefficient valuation is zero. Its reduction $\bar P$ is nonzero and vanishes on $S$, because the translate uses the generic point of $Y$. Differentiate with respect to the $u_i$, extending the derivations to $E$ by separability and to the series coefficientwise. The derivatives preserve integrality and do not decrease valuation. Hence
$$
            (\partial_i y)\cdot\nabla_X P
                =\partial_i P-(\partial_i z/z)\, Z\partial_Z P
$$
is integral. Form the matrix $B$ of rows $\partial_i y$. It contains $t^{-1}I_a$. Choose an invertible submatrix $B_0$ of $a$ columns minimizing the determinant valuation. By Cramer's rule $B_0^{-1}B$ is integral and contains an identity matrix. Its columns corresponding to the chosen transcendence basis are $t^{-1}B_0^{-1}$, so every entry of $B_0^{-1}$ has valuation at least one. Reduction gives
$$
                         \overline{B_0^{-1}B}\nabla_X\bar P=0 .
$$
This gives $a$ independent constant directions of invariance in characteristic zero.

Finally the polynomial coefficients and the $a$ direction vectors satisfy polynomial equations over $\mathbf C$, imposing the support restriction, vanishing on $S$ and the directional derivative identities. Impose nonvanishing of a chosen coefficient and a direction minor by adjoining an inverse to their product. A solution over $E$ gives one over $\mathbf C$ by the weak Nullstellensatz. This proves the lemma.

## 3. Removing the primes of the base

Fix a prime $p\mid q$. Put $P=\log K,\ J=\lfloor K/P\rfloor,\ R_0=p^J$ for large $K$. Put $M=H(C'_q)^L$ with $C'_q$ sufficiently large for (5), and $\Delta=C_\Delta K^2/P$ for a fixed sufficiently large $C_\Delta$ depending only on $q$. We will show that
$$
         K=\log(k/H),\qquad M R_0\Delta^L K^{120}<k,\qquad
                   L\le K/P                                     \tag{4}
$$
is impossible for sufficiently large $K$. This suffices. Failure of (2) with $C_q$ large forces large $K$ and gives the last bound of (4) by taking logarithms. For $L\ge K/(4P)$, take $C_q>C'_q C_\Delta p^4\exp(4)$. The extra $p^{4L}\exp(4L)$ covers $R_0 K^{120}$, giving the middle bound. For $L<K/(4P)$, the logarithm of $M R_0\Delta^L K^{120}/H$ is at most $K/2+o_q(K)$, again giving the middle bound.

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
        &b/A\gg_q k/\Delta^L>M R_0 K^{120},\qquad h+1\le t\le L-1.
 \end{split}                                                     \tag{7}
$$
The product bound counts each unbroken adjacent ratio once. The list has at most $t$ adjacent pairs and exactly $h+1$ breaks.

Write $W_i$ for the numerical sum of groups zero through $i$, divided by $C$, for $0\le i\le h$. Define $\beta=W_0,\ \gamma_i=W_i/W_{i-1}$ for $1\le i\le h$. Each $W_i$ is a $p$-unit because the omitted exponents start above $u_p$. More precisely
$$
         v_p(Y_0^k-\beta\textstyle\prod_i\gamma_i)\ge b/2,\qquad
               v_p(\gamma_i-1)\ge s_i/2 .                      \tag{8}
$$
Indices of $\gamma_i$ run from 1 to $h$, as do those of $g_i,y_i,v_i$ below. Other index ranges will be specified separately. In fact division by $C$ costs $u_p\le M$ in each difference, and $s_1>\Delta M$. For the logarithmic height $h_{\mathbf Q}(a/d)=\log\max(|a|,|d|)$ in lowest terms, one has
$$
                    h_{\mathbf Q}(\beta)\ll_q S_0,\qquad
                    h_{\mathbf Q}(\gamma_i)\ll_q S_i,           \tag{9}
$$
by the bounds on the coefficients, $\log C$ and the exponents in each partial sum. Empty intermediate lists, with $h=0$, are allowed.

## 5. The evaluation matrix

Set $n_*=h+1$. Choose $u_0=(\log 2)/128,\ t_0=1000/u_0$ and a sufficiently small positive $c$ depending only on $q$. Take
$$
  \begin{split}
    U&=\lfloor u_0 b/K\rfloor,\quad
    V=bK/P,\quad
    T=\lfloor t_0 P\rfloor,\\
    D_0&=U,\qquad D_i=\lceil V/s_i\rceil\quad(1\le i\le h).
  \end{split}
$$
All these quantities tend to infinity uniformly by (4) and (7). Take all integral $a,l_0,\ldots,l_h$ satisfying
$$
           a+k l_0\equiv0\pmod{R_0},\qquad
           A |a|+\sum_{i=0}^h S_i |l_i|\le c b/P.
$$
With $e=2(p-1)$ form points of $G$ with coordinates
$$
 \begin{split}
         x&=(a+k l_0)/R_0,\qquad y_i=l_i-l_{i-1}\quad(1\le i\le h),\\
         z&=\left(Y_0^a\beta^{l_0}\prod_i\gamma_i^{l_i}\right)^e .
 \end{split}                                                     \tag{10}
$$
The even power makes $z>0$. The formula defines a homomorphism on the entire sublattice specified by the congruence. Restricting to this sublattice raises a valuation in §10. The matrix has one column for each point and rows
$$
     \binom{x}{u}\prod_i\binom{y_i}{v_i}\,z^j,\qquad
                   0\le u<U,\quad \sum_i s_i v_i<V,\quad 0\le j<T.
                                                                    \tag{11}
$$
All indices are nonnegative integers. Write $C(W)$ for the number of such $h$-tuples $\mathbf v$ with $\sum_i s_i v_i<W$, and $N=U T C(V)$ for the number of rows. Generalized binomial polynomials have integer values at all integers, positive or negative. The polynomials in (11) are independent since their leading monomials are distinct. Their weighted degrees in §2 are at most 3 since $\sum_i v_i/D_i\le\sum_i s_i v_i/V<1$.

**Lemma 4.** The matrix has rank $N$ over $\mathbf Q$.

We prove this in §§6–9. Fix $C_z=C_z(q)>0$ large enough for
$$
          h_{\mathbf Q}(z)\le C_z\left(A|a|+\sum_{i=0}^h S_i|l_i|\right),
$$
using (9). The choices can be made in order. Take $0<c<1$ with $C_z t_0 c<u_0$, then $0<c_1<\min(c/1000,u_0/100)$, and finally $C_\Delta$ with $c_1 C_\Delta/6>\exp(120)$. Nothing in (9) requires the constant $C_z$ to depend on $C_\Delta$.

## 6. The smaller grids

Suppose a nonzero polynomial $F$ of weighted degree at most 3 vanishes throughout the grid. We use $F$ from now on for this polynomial. During the proof we keep an ordered subset of the additive coordinates, always retaining 0. Relabel the retained indices $0,\ldots,n-1$ at each stage, carrying along the original $s_i,S_i,D_i,\rho_i$ and the associated multiplicative bases. Thus $s_{i+1}>\Delta S_i$ still holds, with $s_n=b$ for the last comparison. The grid at each stage has the form
$$
 x=(a+k l_0)/R_0,\qquad y_i=l_i-l_{i-1}\ (i>0),\qquad
           z=\lambda^a\prod_{i=0}^{n-1}\lambda_i^{l_i},                     \tag{12}
$$
where $\lambda>1,\ \lambda_i>0$. Initially $\lambda=Y_0^e$. Retain the congruence in §5 and a bound on $A|a|+\sum_{i=0}^{n-1} S_i|l_i|$, initially $cb/P$. At each stage assume the remaining bound is at least $cb/(2P)$. We will justify this for the entire construction.

Write $d'=n_*-n$ and put
$$
 \theta=\exp\left(-\frac{d'P}{10n_*}\right),\quad
 L_i=\frac{c_1 b}{S_i K},\quad I_0=\frac{c_1 b}{A R_0 K},\qquad
                         \Pi=\prod_{i=0}^{n-1}D_i .
$$
Let $\widetilde\Omega$ be the points of (12) given by
$$
    |l_i|\le\theta L_i,\quad
      a=R_0 v+\xi(l_0),\quad |v|\le\theta I_0,
$$
where $0\le i<n$ and $\xi(l_0)\equiv-k l_0\bmod R_0$ is a fixed representative of absolute value at most $R_0/2$, with $\xi(0)=0$. Use $\mathcal R$ for the same box with $\theta$ replaced by 1. All widths tend uniformly to infinity by (7), $L_i\ge c_1\Delta/K$ and $\theta\ge K^{-1/10}$. Write $\Omega$ for the additive projection of $\widetilde\Omega$. It recovers the parameters, since even for $|a|\le10R_0 I_0$ the interval length is less than $k$ by $b\le B=O_q(kA)$. Thus $x$ recovers $a,l_0$, then all the differences recover the remaining parameters.

We record two size facts. First,
$$
                  L_i\le D_i,\qquad
             L_{i-1}/D_i\ge c_1 C_\Delta/2\quad(i>0),
                        \qquad L_0\le D_0 .                      \tag{13}
$$
Indeed $D_i$ is between $bK/(P s_i)$ and twice this for $i>0$. Also $L_0/D_0\le2c_1/(u_0 S_0)$. Second,
$$
             \frac{|\Omega|}{\Pi}
                  \ge K^{110+d'}(c_1 C_\Delta/2)^n .              \tag{14}
$$
To see this, the left side is at least $\theta^{n+1} I_0\prod_{i=0}^{n-1}(L_i/D_i)$, by counting the parameters. We have
$$
 \frac{L_i}{D_i}\ge\frac{c_1 P}{2K^2\rho_i}\quad(i>0),\qquad
 \frac{L_0}{D_0}\ge\frac{c_1 P}{2K^2 M\rho_0}.
$$
Thus using $I_0\gg_q k b/(B R_0 K)$, the lower bound is
$$
 \gg_q\theta^{n+1}\frac{k}{M R_0 K}
        \frac bB \Big(\prod_{i=0}^{n-1}\rho_i\Big)^{-1}
                     (c_1 C_\Delta/2)^n \Delta^{-n}.
$$
The product in (7) can only decrease after deletion. Apply (4) and (7), with the original $t-h-1=t-n_*$, to obtain a lower bound
$$
             \gg_q K^{119}\theta^{n+1}\Delta^{d'}
                                          (c_1 C_\Delta/2)^n .
$$
This gives (14) since $\theta^{n+1}\ge K^{-d'/5}$ and $\Delta>K^{3/2}$.

## 7. Points in affine subspaces

For a set $A'$ write $A'(j)$ for the set of sums of $j$ elements, allowing repeats. Put $A'(0)=\{0\}$ in additive group notation.

**Lemma 5.** Suppose $F$ vanishes throughout the current grid as in §6. For every affine $s$-plane $H'$ in the additive space with $1\le s\le n$,
$$
                       |(\Omega\cap H')(s)|\le K^{10s}D(H').     \tag{15}
$$
**Proof.** Denote the standard coordinate directions by $e_0,\ldots,e_{n-1}$. We first give a counting argument for any affine $a'$-plane whose direction space omits $e_0$. With $|a|\le 4R_0 I_0$ and $|l_i|\le2L_i$, the number of grid parameters on it is at most $C^{a'}D(H'')$, where $H''$ is this plane and $C$ is an absolute constant. The assertion includes $a'=0$.

Project by $\pi$ modulo the direction space, and put $w_0=\pi(e_0)/R_0\ne0,\ w_i=\pi(e_i)$ for $i>0,\ w_n=0$. The image on the affine plane is fixed and is
$$
           a w_0+l_0(k w_0-w_1)
                   +\sum_{i>0}l_i(w_i-w_{i+1}) .                \tag{16}
$$
Choose a basis $w_i,\ i\in J'$, greedily in decreasing index order. The coordinate functions outside $J'$ are independent on the direction space. Set
$$
             f=\max\{i:w_0\in\operatorname{span}(w_i,\ldots,w_{n-1})\}.
$$
Then $f\in J'$ and $0\in J'$ only if $f=0$. Write $c'=l_f,\ u_i=l_i-c'$ for $i<f$ and $u_i=l_i$ for $i>f$. The contribution of $c'$ telescopes to $c'(k w_0-w_{f+1})$.

Fix the $u_i$ outside $J'$. If $f>0$, these include $u_0$. Equation (16) determines all other $u_i$ with $i<f$ modulo the span starting at $f$, since the selected differences $w_i-w_{i+1}$ there are independent in this quotient by reverse triangularity. Modulo the span starting at $f+1$, it then determines $a+k c'$ since $w_0$ survives. The length of the allowed $a$-range is less than $k$, so $a,c'$ are determined. Reverse triangularity now determines the remaining selected $u_i$. There were at most $C L_i$ possible choices for each omitted $u_i$ since $L_i\ge L_f$ when $i<f$. Inequality (13) gives the claimed count.

**A line cannot survive all shifts.** There is no $g\in G$ for which $F$ vanishes on $g+\mathbf C e_0+r$ for every $r\in\mathcal R$. Otherwise consider $F$ as a polynomial in $x$ and take a nonzero coefficient. For each fixed tuple of the $l_i$, varying $v$ gives more than $3T$ different last coordinates since $\lambda>1$ and $I_0\gg_q K^{119}$. Hence each coefficient in $z$ of the chosen polynomial must vanish on all the shifted differences $l_i-l_{i-1}$. Choose a nonzero one, and call it $Q$. If $n=1$ it is a nonzero constant. Otherwise, keeping $l_{n-1}$ fixed, substitute the shifted differences into $Q(y_1,\ldots,y_{n-1})$. Its lexicographically leading monomial in $l_0,\ldots,l_{n-2}$ has the original leading exponents $b_1,\ldots,b_{n-1}$ with coefficient unchanged up to sign. This follows by successively taking the highest powers, since $l_0$ occurs only in the first difference, and so on after that variable is eliminated. But $b_i\le3D_i$, and (13) gives more than $3D_i$ choices for $l_{i-1}$. Successive univariate root bounds contradict the nonzero leading coefficient.

**Counting a small piece.** Take all parameter sums of $s$ points lifting elements of $\Omega\cap H'$. Give parameter space the norm
$$
           \max\left(\frac{|a|}{2R_0 I_0},\max_i\frac{|l_i|}{L_i}\right).
$$
The sums lie in the ball of radius $s$ and in a real affine space of dimension at most $s+1$. Indeed their additive images lie in a translate of the $s$-dimensional direction space $H$ of $H'$. Real independent vectors with real coordinates are also complex independent, and the parameter map to the additive coordinates has kernel of real dimension one. Partition these sums into at most $(C s^2)^{s+1}$ parts of diameter at most $1/(s+1)$. For instance take a maximal set separated by $1/(2(s+1))$, compare volumes of disjoint balls of half that radius with a ball of radius $2s+1$ in the affine space, then assign each sum to a nearest center. We allow $C$ to increase by absolute factors.

Within one nonempty part subtract one fixed vector of the part and map the differences to $G$ by (12), calling their images $S'$. The residue is preserved. These points have distinct additive projections since the $a$-range for the differences has length below $k$. The identity belongs to $S'$ and the additive images are in $H$. Sums of up to $s+1$ lifts have norm at most 1. Adding any one member of $\mathcal R$ keeps the weighted sum of parameter magnitudes at most
$$
                  2c_1(n+2)b/K\le cb/(2P).
$$
If $H$ omits $e_0$, the count proved using (16) gives $|S'|\le C^s D(H)$.

Otherwise in $H\times\mathbf C^\times$ form the nested sets
$$
     V_j=\{g:F(g+u+r)=0\text{ for every }u\in S'(j),\
                  r\in\mathcal R\},\qquad 0\le j\le s+1 .
$$
They contain the identity by the size estimate, and $V_0$ is proper by the line assertion. Since $\dim V_0\le s$, two consecutive dimensions agree. For one such pair $V_{j-1},V_j$ choose a top-dimensional irreducible component $X$ of $V_j$. Then $X+w,\ w\in S'$, are components of $V_{j-1}$, since they are contained there and have its dimension. The sum of the degrees of the distinct ones is at most $3^{s+1}T D(H)$ by §2.

Let $H''$ be the space of additive directions preserving $X$ by translation, of dimension $a'$. It omits $e_0$ by the line assertion and $X\subset V_0$. If two translates coincide, their additive difference lies in $H''$. Indeed the subgroup stabilizing $X$ is closed, by testing containment under translation at every point of $X$ and using irreducibility. The last coordinate of the difference is a positive number $\eta$. When $\eta=1$, use integer multiples and polynomial continuation. When $\eta\ne1$, the powers of the difference are Zariski dense in the product of its additive line and the multiplicative group. A polynomial relation would give a sum $\sum_i p_i(m)\eta^{im}=0$ for all integers $m\ge0$. Divide by the largest exponential and let $m\to\infty$, then repeat to see each coefficient polynomial vanishes. The assertion for zero additive difference is immediate.

Each translate has degree at least $3^{a'}D(H'')$ by §2. The count from (16) on an affine translate of $H''$ shows that each is obtained from at most $C^{a'}D(H'')$ shifts in $S'$. Hence $|S'|\le C_2^s T D(H)$ with an absolute constant $C_2$. Multiplying by the number of parts proves (15), since $(C s^2)^{s+1}C_2^s T\le K^{10s}$ uniformly for $1\le s\le n\le K$ and large $K$.

## 8. A variety of translates

We compare point counts divided by degree across dimensions. The argument using sums inside affine spans draws on [Fischler and Nakamaye, proof of Theorem 0.3](https://numdam.org/item/10.5802/aif.2880.pdf#page=17). We prove the form we need.

In the additive space put
$$
           B_j'=\max_{\dim X=j}\frac{|\Omega\cap X|}{\deg X}
$$
over irreducible closed $X$. These maxima exist since the numerators are bounded integers, the denominators positive integers and there is a positive candidate in each dimension. For $m=\lceil K^{12}\rceil$ we claim $B_j'\le m^j$. Indeed $B_0'=1$. Suppose $B_j'>m B_{j-1}'$, and take a maximizing $X$. Let $H'$ of dimension $s\ge j$ be its affine span. Using the $s$ independent coordinates giving $D(H')$, take all monomials of individual degrees at most $\lfloor m/s\rfloor D_i$. They are independent on the translate spanned by $X(s)$. Each is representable in degree $m$ in the embedding, grouping one variable at a time into blocks of size $D_i$ and padding with 1. Their number is at least $\lfloor m/s\rfloor^s D(H')$, which exceeds the bound of (15).

Thus some polynomial in this span vanishes on $(\Omega\cap X)(s)$ without vanishing identically on the affine span of $X(s)$. Any translate of the polynomial retains the same degree bounds. If it vanishes on $\Omega\cap X$, it must vanish on all of $X$, since a proper cut would give
$$
                   |\Omega\cap X|\le m B_{j-1}'\deg X
$$
by §2. Releasing the $s$ summands successively gives vanishing on $X(s)$. This is impossible since $X(s)$ is dense in its affine span. To see the density, translate $X$ to contain 0. The closures of its successive sums are nested and irreducible. Equality of consecutive dimensions implies equality of the sets, so the earlier set is invariant by translation by every element of $X$ and hence by its entire linear span by polynomial continuation along integer multiples. Otherwise the dimensions grow by at least one per step until reaching $s$. This proves the claim.

In $G$ define
$$
               \mathcal R_j=\max_{\dim Y=j}
                           \frac{|\widetilde\Omega\cap Y|}{\deg Y}
$$
on irreducible closed varieties. The additive projection is injective on the grid and cannot increase degree by §2. Thus $\mathcal R_j\le m^j$. But the zero set of $F$ contains $\widetilde\Omega$, is of pure dimension $n$, and has total degree at most $3^{n+1}T\Pi$. It follows from (14) that
$$
                   \mathcal R_n\ge\frac{|\Omega|}{3^{n+1}T\Pi}
                              \ge K^{100+d'}\exp(100n).
$$
Choose the smallest $l$ maximizing $\mathcal R_j$ on $0\le j\le n$, and choose $Y$ realizing $\mathcal R_l$. Then $\mathcal R_l>\mathcal R_{l-1}$, since $\mathcal R_0=1$, and
$$
                 13P l\ge l\log m\ge (100+d')P+100n .
                                                                  \tag{17}
$$
In particular $l-2\ge d'/20+n/P\ge n_*/P$ for $P\ge20$.

Decrease the bound on the weighted sum of parameter magnitudes by $\theta c_1(n+2)b/K$. For any grid point $s'$ in the smaller range, $F(s'+\cdot)$ vanishes on $\widetilde\Omega$, by the triangle inequality and additivity of the congruence. It must vanish on $Y$, since otherwise the hyperplane cut gives $|\widetilde\Omega\cap Y|\le \mathcal R_{l-1}\deg Y$. This works with the same $Y$ for all these $s'$. Lemma 3 therefore gives a nonzero polynomial of weighted degree at most 3 on the smaller grid, vanishing there and invariant under at least $l-1$ independent additive directions.

## 9. Deleting coordinates

Use the polynomial given by §8, still denoted by $F$. We explain how to delete at least $l-2$ indices. Keep index 0 throughout. Denote the entire space of additive directions preserving $F$ by $U'$ and write $w_i=e_i\bmod U'$, using unscaled coordinate vectors. As long as the $w_i$ with $i>0$ are dependent, choose $i>0$ with $w_i$ in the span of the later $w_j$. Write $i^+$ for its successor and $i^-$ for its predecessor. Use $e_{i^+}=0,\ D_{i^+}=0$ if there is no successor.

Varying $l_i$ by $m'$ moves the additive point by $m'b_i$ with $b_i=e_i-e_{i^+}$, and multiplies the last coordinate by $\lambda_i^{m'}$. The additive direction modulo $U'$ is represented by a combination of the later coordinate vectors. Since the $D_j$ for $j>0$ decrease, the total degree in those later variables is at most $3D_{i^+}$. It follows that the degree in a displacement along $b_i$ with the last coordinate fixed is at most $3D_{i^+}$.

Fix all other parameters, reducing their available bound by $S_i L_i$ to allow $|l_i|\le L_i$. If $F$ is independent of $z$ or $\lambda_i=1$, this gives a polynomial in $l_i$ with more roots than its degree, by (13) for a successor and the bound $L_i\gg_q K/P$ otherwise. Its restriction with last coordinate fixed vanishes identically.

If $F$ depends on $z$ and $\lambda_i\ne1$, instead allow $|l_i|\le4T L_i$ at cost $4T S_i L_i$. We obtain a vanishing exponential polynomial
$$
           \sum_{j=0}^{3T}(\lambda_i^j)^{m'} P_j(m'),
                   \qquad m'=l_i,\quad\deg P_j\le 3D_{i^+}
$$
on at least $(3T+1)(3D_{i^+}+1)$ consecutive integers. Since $\lambda_i>0$ and $\lambda_i\ne1$, all the bases are distinct. Hence every $P_j$ vanishes identically. In fact for the forward shift $E$ the operator $\prod_j(E-\lambda_i^j)^{3D_{i^+}+1}$ annihilates this sequence. Its leading and constant coefficients are nonzero, giving propagation of zeros in both directions. Now omit one factor, with all its multiplicity. The resulting operator kills all other terms and, on removing the surviving exponential, acts on polynomials by a triangular matrix with nonzero diagonal. This proves the assertion. The $P_j$ are restrictions of coefficients in $z$ times nonzero constants. Select any nonzero coefficient polynomial of $F$ in $z$, the same one for all settings of the other parameters. It has all the previous additive invariances. From this point on the polynomial can remain independent of $z$, by Lemma 3. Thus this increased cost is paid at most once in the entire proof.

In both cases replace the resulting polynomial by its highest nonzero derivative along $b_i$, possibly the derivative of order zero. It is invariant along $b_i$, retains all previous invariances, and vanishes on the remaining parameter range at $l_i=0$ by the identically vanishing restrictions. Set coordinate $y_i=0$, replacing its successor by $y_i+y_{i^+}$ if present. This preserves a nonzero polynomial since every additive point translates to this slice along $b_i$. Its weighted degree is still at most 3. In the new grid the successor coordinate is $l_{i^+}-l_{i^-}$ and the removed multiplicative factor equals 1. This restores (12).

The quotient dimension by additive invariances cannot increase. Indeed the restriction to the slice is invariant by the intersection of the old direction space with the slice. Repeat until the remaining $w_i,\ i>0$, are independent, recomputing $U'$ at each deletion. There are then at most $n-(l-1)$ such indices by §8. Including 0, the new dimension is at most $n-l+2$.

Finally the total cost of the reductions of the parameter range is small. By (17), at every completed stage $d'$ increases by at least $n_*/P$, so the sum of all $\theta$ used is at most $\sum_{j\ge0}\exp(-j/10)<11$. Counting also the costs of individual deletions, every partial cost is at most
$$
       c_1\big(11(n_*+2)+n_*+4T\big)b/K < cb/(2P)
$$
for large $K$, by $n_*\le K/P,\ T=O(P)$. This validates the assumed remaining bounds in §6 at all stages. The strictly decreasing positive integer $n$ cannot continue indefinitely, proving Lemma 4.

## 10. Size and divisibility

Choose a nonzero $N$-rowed square minor $\mathcal D$ from Lemma 4. For an integer $w$ and $0\le j<D$,
$$
             \log\max(1,|\tbinom{w}{j}|)
             \le D(1+\log(1+|w|/D)).
$$
Indeed the absolute value is at most $\binom{|w|+D}{D}$, and $D!\ge(D/\exp(1))^D$. The logarithmic cost from the $x$ factor of (11) is therefore at most
$$
            U(1+\log(1+b(A^{-1}+k/S_0)/U))\le(u_0+o(1))b,
$$
since $A\ge\log 2$ and $k/S_0\le k/H=\exp K$. For $y_i$ it is at most
$$
           O\left(\frac{b K}{P s_i}(1+\log(1+s_i))\right),
$$
since $|y_i|\le2b$ and $D_i\asymp bK/(P s_i)$. The sum of these bounds is $O_q(bP/K)=o_q(b)$. Indeed $s_i\ge\Delta^i$, and $(1+\log(1+s))/s$ decreases. These estimates allow $\log Y_0$ to be arbitrarily large compared with $k$.

For each column multiply by the positive denominator of $z$ raised to the power $T$. This is a $p$-unit. The logarithm of the absolute value of the resulting integer multiple of $z^j$ is at most
$$
                T h_{\mathbf Q}(z)\le C_z t_0 c b<u_0 b .
$$
Let $Q$ be the product of these clearing factors over the columns. By expansion into $N!$ terms the nonzero integer $Q\mathcal D$ satisfies
$$
             \log |Q\mathcal D|\le(2u_0+o_q(1))Nb .              \tag{18}
$$
Indeed $\log N=O_q(K\log(b K))=o_q(b)$ by (4) and (7).

Set $\alpha=Y_0^{e R_0}$ and $g_i=(\prod_{r=i}^h\gamma_r)^e$ for $1\le i\le h$. By (8) and the difference coordinates of (10),
$$
 \begin{split}
   z&\equiv\alpha^x\prod_i g_i^{y_i}
                           \pmod{p^{\lfloor b/2\rfloor}},\\
   v_p(\alpha-1)&\ge1+J,\qquad v_p(g_i-1)\ge s_i/2 .
 \end{split}                                                     \tag{19}
$$
Indeed the exponent of $\gamma_r$ before taking the $e$-th power in the product on the right is $l_r-l_0$. Substitute $Y_0^k\equiv\beta\prod\gamma_i$ using $R_0x=a+k l_0$. Negative powers are allowed since all bases are units. The first valuation follows from Fermat's theorem and raising to the $p$-th power $J$ times, and the second from $s_r\ge s_i$ for $r\ge i$.

Work with rows restricted to the columns of the minor. By (19) each row of (11) agrees modulo $p^{\lfloor b/2\rfloor}$ with a $p$-adically integral combination of rows
$$
                  \binom{x}{r_0}\prod_i\binom{y_i}{r_i},
                                    \qquad r_i\ge0 ,             \tag{20}
$$
with coefficients of valuation at least
$$
                    (1+J)(r_0-u)_+ +\sum_{i=1}^h
                             (s_i/2)(r_i-v_i)_+ .               \tag{21}
$$
To see this, expand $(\alpha^j)^x$ and $(g_i^j)^{y_i}$ in powers of $\alpha^j-1,g_i^j-1$. These binomial series converge even for negative arguments. Products of two binomial polynomials of indices $v,l$ are integer combinations of binomial polynomials of indices at most $v+l$, by finite differences. Thus for index $r_i$ the expansion must use $l\ge(r_i-v_i)_+$, proving (21). One can truncate the series at any fixed precision before multiplying.

Put $m_*=\lfloor b/4\rfloor$. Modulo $p^{m_*}$ it suffices to retain the common set of rows (20) with
$$
                        r_0<U+\lceil bP/K\rceil,\qquad \sum_i s_i r_i<V+b.
$$
Indeed a shift costing less than $m_*$ in (21) raises the weighted sum by less than $2m_*$ and the first index by less than $m_* /(1+J)\le bP/K$. Counting by unit cubes in the weighted simplex gives
$$
         \frac{W^h}{h!\prod_i s_i}\le C(W)\le
                      \frac{(W+\sum_i s_i)^h}{h!\prod_i s_i}.
$$
The case $h=0$ has $C(W)=1$ for $W>0$. Since $\sum_i s_i\le h b/\Delta=o(b)$, the number of retained rows, divided by $N$, is at most
$$
     \frac{U+\lceil bP/K\rceil}{U T}\frac{C(V+b)}{C(V)}
          \le\left(\frac{1}{u_0 t_0}+o(1)\right)\exp(1+o(1))<\frac12 .
$$
Here $h\le K/P$, so $(1+(b+\sum_i s_i)/V)^h\le\exp(1+o(1))$. It is important in (21) to charge only the positive increases of the individual indices. The weighted simplex itself has radius $V$, which is much larger than $b$.

Each row of $\mathcal D$ is now the sum of an integral combination over $\mathbf Z_p$ of fewer than $N/2$ common rows and an error row divisible by $p^{m_*}$. In every nonzero term of the multilinear expansion at least $N/2$ error rows must occur, by linear dependence of any larger collection of the common parts. Since $Q$ is a $p$-unit,
$$
                 v_p(Q\mathcal D)\ge m_* N/2 .
$$
As $m_*=\lfloor b/4\rfloor$ and $2u_0=(\log 2)/64$, this contradicts (18), proving Theorem 1.

The proof bounds the exponent of an actual power. In the application $1+169\cdot29^{2b}=D Y^2$ the exponent 2 is fixed. Estimate (2) gives no lower bound of the required size for the moving squarefree kernel $D$.

## 11. Uniformity in the base

Here we use all the primes of a divisor of the base on the same integer minor.

**Theorem 6.** Let $0<\eta\le1$ be fixed. Suppose $q,Y,k\ge2,\ L\ge1$ are integers and
$$
           Y^k=1+\sum_{j=1}^L c_j q^{m_j},
        \qquad 0\ne c_j\in\mathbf Z,\quad m_j\in\mathbf Z_{>0}.
$$
Suppose $Q_0\mid q,\ Q_0\ge q^\eta,\ Y\equiv1\bmod Q_0$. Set
$$
                H=1+\log_q(1+\textstyle\sum_j|c_j|),\qquad
                K=\max(1,\log(k/H)).
$$
Then (2) and (3) hold with an effective constant $C_\eta$ independent of the base. Here $L$ counts only the terms after 1.

In particular, for
$$
        Y^k=1+q^a+q^b+q^c+q^d,\qquad 0<a<b<c<d,\qquad
                       \gcd(k,\varphi(q))=1,
$$
the exponent $k$ is bounded by an absolute effective constant. In fact $Y$ is a unit modulo $q$ of order dividing both $k$ and $\varphi(q)$. Hence one can take $Q_0=q,\ \eta=1$, and $H\le1+\log_2 5$. This applies also to composite exponents.

**Proof.** We give the changes to the preceding proof, using natural logarithms except when a base is displayed. The implied constants may depend only on $\eta$. With $P=\log K$ put
$$
  J=\left\lfloor\frac{K}{P\log Q_0}\right\rfloor,\quad
  R_0=Q_0^J,\qquad \Lambda=\min(\log Q_0,K/P).
$$
In particular
$$
        R_0\le\exp(K/P),\qquad \frac1{1+J}\le\frac{P\Lambda}{K}.
                                                                  \tag{22}
$$
These include $J=0$ for large $Q_0$. Put $M=H,\ \Delta=C_\Delta K^2/P$ with $C_\Delta$ sufficiently large depending on $\eta$. We again need only contradict (4) for large $K$, by the argument of §3 with $R_0\le\exp(K/P)$.

There is no preliminary removal of primes. The constant term cannot belong to a vanishing subsum by reduction modulo $q$. After removing all vanishing subsums and combining equal exponents, take $F=Y^k,\ Y_0=Y,\ C=1,\ A=\log_q Y\ge\eta$ in §§3–4. Now $t\le L$. Since the sum of absolute coefficients is at most $q^H$, the two size estimates for $F$ give $B\asymp_\eta k A$ uniformly. Indeed the terminal block proof uses $D=\lceil H+1\rceil+1$, and $LD=O(LH)=o(k)$. The grouping and (7) hold with the final bound $t\le L$ in place of $t\le L-1$.

Each partial sum starting with 1 is congruent to 1 modulo $q$. Thus (8) holds simultaneously at every $p\mid Q_0$ with the right sides multiplied by $v_p(Q_0)$, and $h_{\mathbf Q}(\beta)\le2 S_0\log q,\ h_{\mathbf Q}(\gamma_i)\le2 S_i\log q$. Use $e=2$ in (10), so that
$$
           h_{\mathbf Q}(z)\le4\log q
                      \left(A|a|+\sum_{i=0}^h S_i|l_i|\right).
$$
Choose $c$ with $4t_0 c<\eta u_0$, followed by $c_1,C_\Delta$ as in §5. In (11) use
$$
                   U=\lfloor u_0 b\Lambda/K\rfloor ,
$$
leaving $T,V$ unchanged.

For the rank proof the changed degree bound enters through the estimates on $L_0/D_0$. They still hold in the required form, since
$$
 \frac{c_1 P}{2K^2 M\rho_0}
           \le\frac{c_1}{u_0\Lambda M\rho_0}
           \le\frac{L_0}{D_0}\le\frac{2 c_1}{u_0\log 2}<1.
$$
In (14) the remaining power of $\Delta$ after using (7) is at least $\Delta^{L-t+d'}\ge\Delta^{d'}$. The injectivity of the additive projection still follows from $b/A\ll_\eta k$. No step in §§7–9 uses the size of the base or requires $J>0$. Thus the rank conclusion is unchanged.

At the ordinary absolute value the $x$ factor now costs at most
$$
                 (u_0+o_\eta(1))b\Lambda
                 \le(u_0+o_\eta(1))b\log Q_0.
$$
Here $k/S_0\le\exp K,\ A^{-1}\le1/\eta,\ b/U=O(K)$. The estimate for the $y_i$ is unchanged and the cleared $z^j$ costs at most $4t_0 c b\log q<u_0 b\log Q_0$. Therefore
$$
           \log|Q\mathcal D|\le(2u_0+o_\eta(1))N b\log Q_0 .     \tag{23}
$$
The column multiplier $Q$ is prime to $Q_0$.

For every $p\mid Q_0$ the last two estimates in (19) hold with their right sides multiplied by $v_p(Q_0)$. Indeed raising $Y\equiv1\bmod Q_0$ to $Q_0^J$ increases the valuation of its difference from 1 by at least $Jv_p(Q_0)$, by the binomial theorem. The congruence in (19) holds modulo $Q_0^{\lfloor b/2\rfloor}$. The row expansion at $p$ now has cost at least $v_p(Q_0)$ times (21). Modulo $p^{m_*v_p(Q_0)}$, retain
$$
          r_0<U+\lceil bP\Lambda/K\rceil,\qquad
                             \sum_i s_i r_i<V+b ,
$$
by (22). The ratio to $N$ is again at most $(1/(u_0t_0)+o_\eta(1))\exp(1+o_\eta(1))<1/2$. Consequently
$$
             \log|Q\mathcal D|\ge
             \sum_{p\mid Q_0} (m_* N/2)v_p(Q_0)\log p
                                =(m_* N/2)\log Q_0 ,
$$
contradicting (23).

The constants are effective. The geometric steps give finite rank implications with the displayed degree bounds. The covering number in §7 can be taken to be $(1+4(s+1)(2s+1))^{s+1}$ and each omitted parameter in (16) has at most $10L_i$ choices. The remaining large-$K$ conditions follow by elementary estimates on powers, exponentials and logarithms with the choices of §§3–6 and (22). No exceptional set from a Diophantine approximation theorem occurs.

**Residue orders.** More generally, suppose only that $Y^k$ has the displayed representation and $Q_0\mid q,\ Q_0\ge q^\eta$. Write $r$ for the order of $Y$ modulo $Q_0$. Then $r\mid k$, and
$$
                k/r\le H(C_\eta L^2\log(2L))^L
$$
by applying the theorem to $Y^r$ when $k/r>1$. Thus for bounded $H,L$ and prime $k$ sufficiently large, the order has to be $k$ modulo every such divisor. For arbitrary $k$ sufficiently large with $H,L$ bounded, we have $\gcd(q,Y-1)<q^\eta$, by taking this gcd itself as the prospective divisor.

## 12. Small residue orders

We can quantify the dependence on the fraction of the base used. Retain the representation of Theorem 6. For any divisor $Q_0>1$ of $q$, set $D=\log q/\log Q_0$ and $r=\operatorname{ord}_{Q_0}(Y)$.

**Corollary 7.** For every $\delta>0$, with an effective constant depending only on $\delta$,
$$
             k/r\le H D\left(C_\delta D^{1+\delta}
                                      L^2\log(2L)\right)^L .     \tag{24}
$$
For bounded $H,L$ this implies
$$
           \frac{\log\gcd(q,Y-1)}{\log q}
                                \ll_{H,L,\delta} k^{-1/(L+1)+\delta}.
$$
If $k$ is prime, the same bound applies to the logarithmic fraction of $q$ supported on primes $p\ne k,\ p\not\equiv1\bmod k$. Indeed the order on each of the corresponding prime powers divides $k$ and is prime to $k$, hence equals 1.

**Proof.** Replace $Y,k$ by $Y^r,k/r$ to reduce to $r=1$. Take
$$
     K=\max(1,\log(k/(HD))),\qquad P=\max(1,\log K).
$$
We prove the intermediate estimate
$$
              k\le HD\left(C_* D^{1+4/P} K^2/P\right)^L          \tag{25}
$$
with $C_*$ absolute. If (25) fails with $C_*$ sufficiently large, then $K$ is large and $L\le K/P$. Use $J,R_0,\Lambda$ from §11, and $M=H,\ \Delta=C_\Delta D K^2/P$ with an absolute $C_\Delta$. We have
$$
                        HD R_0\Delta^L K^{120}<k.             \tag{26}
$$
If $L\ge K/(4P)$, take $C_*/C_\Delta>\exp(5)$ to absorb $R_0 K^{120}$. If $L\log D\ge K/3$, then $D^{4L/P}$ already absorbs it. Otherwise $\log(\Delta^L)\le K/2+K/3+o(K)$, proving (26) directly.

Now $A=\log_q Y\ge1/D$ so $kA\gg LH$ by (26), and $B\asymp kA$ still holds with absolute constants. Thus $b/A\gg HD R_0 K^{120}$ and $b\gg H R_0 K^{120}$. Use $4t_0 c<u_0$, with the initial parameter bound $cb/(DP)$. Divide every allowance in the parameter ranges of §§6–9 by $D$, including $I_0,L_i$ and every charge against the range. Leave the degrees and row indices unchanged from §11. Then $L_{i-1}/D_i\ge c_1 C_\Delta/2$ by the increased gap. For (14) we have
$$
      I_0\gg\frac{k b}{D B R_0 K},\qquad
      \frac{L_i}{D_i}\ge\frac{c_1 P}{2 D K^2\rho_i}\ (i>0),
            \qquad
      \frac{L_0}{D_0}\ge\frac{c_1 P}{2 D K^2 M\rho_0}.
$$
Each degree ratio therefore contributes the same constant times $\Delta^{-1}/\rho_i$, with the additional $M^{-1}$ at index zero. The initial factor $1/D$ in $I_0$ is paid by (26). The proof of (14) and the remaining rank argument apply with absolute constants.

Finally $|x|\le (b/D)(A^{-1}+k/S_0)\le b(1+\exp K)$. The $y_i$ estimates only improve with the increased gap. The cost for $z$ is at most $4t_0 c b(\log q)/D<u_0 b\log Q_0$. Thus (23) holds with absolute error estimates, giving the same contradiction as in §11.

To deduce (24), bounded $K$ depending on $\delta$ is immediate. Otherwise take $4/P\le\delta/2$. Taking logarithms of (25) gives $K=O(L\log(2DL))$, since the term $2L\log K$ can be absorbed for $K$ larger than a sufficiently large multiple of $L\log(2L)$. Hence
$$
        K^2/P\ll L^2\log(2L)(1+\log D)^2
                  \ll_\delta L^2\log(2L)D^{\delta/2}.
$$
This proves (24). For the stated fraction take $Q_0=\gcd(q,Y-1)>1$, so $r=1$, and solve for $1/D$. The exponent is $-1/(L+1+L\delta)\le-1/(L+1)+\delta$. The case of gcd 1 is immediate. The example $Y=2,\ q=2^k-1$ shows why a condition on residue orders matters for a bound uniform in $q$ when the number of terms is arbitrary.

## 13. Verification and scope

This sharpens [the earlier bound](106-uniform-digits-of-powers.md) and gives an independent proof. The main change is the proof of Lemma 4. In place of losing a factor depending on the total number of scales for each additive coordinate, (15) uses the dimension of the affine subspace being tested. Estimate (17) then pays for the repeated reductions of the available range.

[InterpolationDigits.lean](../lean/InterpolationDigits.lean) proves the consecutive-zero lemma in §9 over every field of characteristic zero, allowing different degree caps for the different bases. It also checks the dimension drop and the cumulative costs. [UniformDigits.lean](../lean/UniformDigits.lean) checks several finite steps also used here, including the determinant divisibility argument. The geometric proof and asymptotic estimates are written arguments.

[interpolation_digits.py](../scripts/interpolation_digits.py) checks 250 translated polynomial limits with their two independent additive invariances. The cases include half-integral powers and last coordinates with poles or zeros. It also checks 360 exponential interpolation matrices by exact modular elimination and 500 highest-derivative and coordinate-merging identities. The finite examples test the constructions and do not establish the general lemmas.
