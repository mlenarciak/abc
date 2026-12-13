# Counting sparse powers by the dimension of their support

**Abstract.** We count positive integral $k$-th powers that are sums of a fixed number of powers of an integer $q$, with fixed nonzero rational coefficients of either sign. Assuming the grid theorem proved in the companion note, the count below $q^B$ is eventually a quasi-polynomial in the integer $B$. We determine the sharp universal exponent for every $k$ and every number of terms. At every threshold where this exponent increases we also give the leading coefficient in every base and for every prescribed list of rational coefficients. The geometric input is a bound on the number of monomials in the $k$-th power of a Laurent polynomial. Equality forces the support to be an affinely independent set.

## 1. Statements

Fix $q\ge2,\ k\ge2,\ m\ge1$ and a vector of nonzero rationals $\mathbf c=(c_1,\ldots,c_m)$. Let
$$
  N_{\mathbf c}(B)=\#\left\{y\in\mathbf Z_{>0}:\
     y^k<q^B,\quad y^k=\sum_{i=1}^m c_i q^{n_i}
                    \text{ for some }\mathbf n\in\mathbf Z^m\right\}.
$$
Exponents may repeat. Each value is counted once. Put
$$
       s=s(k,m)=\max\left\{r\ge1:\binom{k+r-1}{k}\le m\right\}.
$$
**Theorem 1.** As a function of positive integers $B$, the count $N_{\mathbf c}(B)$ is eventually a quasi-polynomial of degree at most $s$. In particular
$$
                         N_{\mathbf c}(B)=O_{\mathbf c,q,k}(B^s).
$$
For every $q,k,m$, some vector of positive integer coefficients attains degree $s$, even with only nonnegative exponents. The conclusion on quasi-polynomials and the upper bound also hold with all exponents constrained to be nonnegative and for a fixed finite union of such representation problems of length at most $m$.

Here an eventual quasi-polynomial agrees, for all sufficiently large arguments, with one rational polynomial on each residue class of a fixed modulus. The degree is the largest degree of the constituent polynomials. Since the count is nondecreasing, the leading coefficient at that degree is the same on every residue class. Indeed comparison with the next residue class puts the coefficients in cyclic nondecreasing order.

For $k=2$, the exponent $s$ is the largest integer with $s(s+1)/2\le m$. Ghioca, Ostafe, Saleh and Shparlinski give a square-sieve estimate in [Theorem 1.2 and the discussion on pp. 3–4](https://arxiv.org/pdf/2102.01949#page=3). Their example using squares of sums gives the triangular lower bound. Our result gives a matching upper bound, including signed coefficients. The count with $y\le X$ is $O((1+\log X)^s)$ by taking $B=\lfloor k\log_q X\rfloor+1$.

Write $d_q(n)$ for the number of nonzero digits of a positive integer in its ordinary base-$q$ expansion. Let $S_{k,m}(B)$ count the positive integral $k$-th powers less than $q^B$ with $d_q\le m$. Let $S^0_{k,m}(B)$ count those not divisible by $q$.

**Theorem 2.** Both counts are eventually quasi-polynomial, with
$$
           S_{k,m}(B)=O(B^s),\qquad S^0_{k,m}(B)=O(B^{s-1}).
$$
Both exponents are attained if $q>k!$ or $k=2$. The implicit constants in digit estimates may depend on $q,k,m$.

Put $m_{k,r}=\binom{k+r-1}{k}$. For each tuple $\nu$ of $r$ nonnegative integers of sum $k$, write $P_\nu(\mathbf a)=\binom{k}{\nu_1,\ldots,\nu_r}\prod_i a_i^{\nu_i}$. Let $A_{q,k}(r)$ count the ordered digit lists $1\le a_1,\ldots,a_r<q$ satisfying
$$
             d_q(P_\nu(\mathbf a))=1\quad\text{for all }\nu .    \tag{1}
$$
Let $A^0_{q,k}(r)$ count the same lists with $a_1^k<q$.

**Theorem 3.** For every $q,k\ge2,\ r\ge1$,
$$
 \begin{split}
 S_{k,m_{k,r}}(B)&=\frac{A_{q,k}(r)}{k^r r!}\,B^r+O(B^{r-1}),\\
 S^0_{k,m_{k,r}}(B)&=\frac{A^0_{q,k}(r)}{k^{r-1}(r-1)!}\,B^{r-1}
                                           +O(B^{r-2}).
 \end{split}                                                     \tag{2}
$$
For $r=1$ the second formula is eventually exact. The same formulas hold with **exactly** $m_{k,r}$ nonzero digits. Apart from sets of the sizes allowed by the respective error terms, the positive $k$-th roots have exactly $r$ nonzero digits and these form a list in (1), ordered from the least significant digit.

For example $A_{2,2}(r)=A^0_{2,2}(r)=1$. In base 29 one has
$$
           A_{29,2}(r)=A^0_{29,2}(r)=3^r+r\,3^{r-1}+r\,2^{r-1}.  \tag{3}
$$
Indeed a digit whose square has one digit must be in $\{1,\ldots,5\}$, since 29 is prime. All lists using only $1,2,3$ work. A digit 4 may occur once with all others at most 3. A digit 5 may occur once with all others at most 2. These are all possibilities by the condition on twice the product.

For higher powers, $A_{2,k}(r)=0$ for $r\ge2,\ k\ge3$. A list would consist of ones and require both $k$ and $\binom k2$ to be powers of two. When $k\ge4$ is a power of two, $k-1$ is a nontrivial odd divisor of $\binom k2$. Taking $r=2$, for each fixed $k\ge3$ only finitely many odd $k$-th powers have at most $k+1$ nonzero binary digits.

**Arithmetic input.** We use the [companion grid theorem, Theorem A](104-powers-at-separated-scales.md). For fixed $q,k$, the $\mathbf n\in\mathbf Z^m$ making a rational Laurent polynomial $F(q^{\mathbf n})$ a rational $k$-th power lie in a finite union of cosets $\mathbf n=\mathbf b+M\mathbf u$ with identities
$$
               F(q^{\mathbf b}\mathbf T^M)=H(\mathbf T)^k        \tag{4}
$$
for rational Laurent polynomials $H$. Conversely every point on each coset qualifies. Here $M$ has independent columns and the $i$-th input on the left is $q^{b_i}\mathbf T^{M_i}$, with $M_i$ the $i$-th row of $M$. We count zero as a power in this input. The counts in this note are positive values only. The results inherit the ineffectivity of the grid theorem.

## 2. A support bound

For a nonzero complex Laurent polynomial $H$, let $d$ be the affine dimension of its exponent support. The Newton polytope is the convex hull of that support.

**Lemma 4.** For every $k\ge1$,
$$
                 |\operatorname{supp}(H^k)|\ge\binom{k+d}{d}.    \tag{5}
$$
For every $k$, equality holds exactly when $H$ has $d+1$ affinely independent terms.

The Newton polytope of a product is the sum of the Newton polytopes. Indeed in each direction the parts of maximal weight multiply without total cancellation. The same argument applies to minimal weights. In particular taking a positive power retains the affine dimension, and the part on a given exposed face of $H^k$ is the corresponding face polynomial of $H$ raised to the $k$-th power.

**Squares.** The case $d=0$ is immediate. Suppose $d\ge1$. If the polytope has $v$ vertices and $e$ edges, then $v\ge d+1$ and $2e\ge dv$. For the latter bound, at each vertex the edge directions span the affine direction space. One way to see this is to slice the polytope close to the vertex by a hyperplane separating it from all the other vertices. The slice has dimension $d-1$ and its vertices lie on incident edges.

Every edge contributes at least one interior term to the support of $H^2$ on the doubled edge. To see this, identify the lattice line with integer exponents and translate its range to $[0,D]$. For the face polynomial of $H$, the smallest positive exponent $a$ gives a nonzero coefficient at $a$ in its square by multiplication with the constant term. If the face has more than two terms, the largest exponent $b<D$ gives another such coefficient at $D+b>a$. Thus
$$
           |\operatorname{supp}(H^2)|\ge v+e
                         \ge (d+1)(1+d/2)=\binom{d+2}{2}.
$$
Equality forces a simplex, with only the two endpoint terms on every original edge and exactly the vertices and edge midpoints on the doubled simplex.

There cannot be another term of $H$. If there were, choose a vertex $v_0$ having barycentric coordinate strictly between zero and one at such a term. Give $v_0$ weight zero and all other vertices weight one by an affine functional. The smallest positive weight $a$ of $H$ then satisfies $0<a<1$. Its layer survives in $H^2$ multiplied by twice the unique weight-zero term. Here weights add, using twice the affine constant in the square. But the vertices and edge midpoints of the doubled simplex have weights $0,1,2$. This is a contradiction. Conversely the square of a polynomial supported on affinely independent vertices has all pairwise sums distinct up to interchange, and has the claimed size.

**General powers.** We supply a separate proof for arbitrary $k$. After removing a monomial and using the lattice spanned by the support differences, take exactly $d$ variables and write $E_j=X_j\partial_{X_j}$. We will need the following observation on logarithmic normal directions.

**Logarithmic normals.** If $f$ is irreducible of full support dimension $d>0$, then on the smooth part of $f=0$ in the complex torus the directions
$$
                         [E_1 f:\cdots:E_d f]
$$
are Zariski dense in projective $(d-1)$-space.

For $d=1$ this is immediate. Otherwise work in local complex logarithmic coordinates at smooth points, writing the hypersurface as a graph $y_d=g(y_1,\ldots,y_{d-1})$ where $X_j=\exp y_j$. The indicated map in one projective chart is the gradient of $g$ up to sign. Suppose it fails to be dense. Then it has no local full-rank point, since a nonempty complex open subset is Zariski dense. Choose a connected patch where the gradient map has constant maximal rank $r<d-1$. By the constant rank theorem, after further restriction the image is a manifold and the fibers are smooth. At a given image point the tangent spaces to a local fiber are all the same. In fact they are the kernels of the symmetric Hessian of $g$, and hence equal to the orthogonal complement, for the nondegenerate complex bilinear dot product, of the fixed image tangent space. Consequently each fiber contains an open piece of an affine subspace. This follows by composing the inclusion of the fiber with the quotient by its fixed tangent space, whose derivative is zero along the fiber. Its graph is also affine along the fiber since $g$ has constant gradient there.

It follows that through every point in this patch of the logarithmic hypersurface there is a nonconstant affine line segment $y+t v$ contained in it. For $f=\sum_a c_a\mathbf X^a$, this gives
$$
                       \sum_a c_a e^{a\cdot y}e^{t(a\cdot v)}=0 .
$$
Distinct complex exponential functions in $t$ are linearly independent by the Vandermonde determinant on their derivatives at 0. Grouping by equal $a\cdot v$, some nonempty proper partial sum of $f$ vanishes at the point, since $v\ne0$ and the support spans affinely. There are finitely many such partial sums. Their product vanishes on an open patch of the irreducible hypersurface and hence is divisible by $f$. For the last implication one can use the resultant in a graph coordinate. If a Laurent polynomial on the patch were coprime to $f$, after removing monomial factors the nonzero resultant would vanish on the open projection to the other coordinates, which is impossible. By irreducibility $f$ divides a proper partial sum. This is impossible by support widths. In every direction the width of a product is the sum of widths, and a partial sum has width at most that of $f$. The quotient would have zero width in every direction and therefore be a monomial, contradicting the smaller number of terms in a proper partial sum. This proves density.

**Independent derivatives.** Suppose a nonzero Laurent polynomial $G$ is divisible by $f^k$ for such an irreducible $f$. Then the Laurent polynomials
$$
                       E^{\mathbf a}G,\qquad |\mathbf a|_1\le k ,
$$
are linearly independent over $\mathbf C$. If a relation has top homogeneous symbol $P_r\ne0$ of degree $r\le k$, write $G=f^m V$ with $m\ge k$ and $f\nmid V$. Divide the relation by $f^{m-r}$ and reduce modulo $f$. By the product rule the result is
$$
            m(m-1)\cdots(m-r+1)V\,P_r(E_1 f,\ldots,E_d f)=0
                                      \pmod f .
$$
The case $r=0$ is immediate. For $r>0$, density of logarithmic normals contradicts $P_r\ne0$. Since the Euler derivatives use only the original monomials of $G$, the independence gives the bound $\binom{k+d}{d}$ on their number.

**Induction.** The case $d=0$ is immediate. Choose a nonunit irreducible factor $f$ of $H$, with support dimension $t>0$. If $t=d$, apply the preceding argument to $G=H^k$. Otherwise, after removing a monomial and applying a unimodular lattice change, $f$ uses only the first $t$ variables and has full support dimension there. Such a change exists by taking the saturated lattice in the rational span of the support differences. Each nonzero coefficient of $H^k$ in the remaining $d-t$ variables, viewed as a Laurent polynomial in the first $t$, is divisible by $f^k$ and has at least $\binom{k+t}{t}$ terms. The number of these coefficients is at least $\binom{k+d-t}{d-t}$ by induction, specializing the first variables to generic nonzero complex values preserving both supports in the remaining variables. The projection of the affine span of the support of $H$ has dimension $d-t$. Multiplying these lower bounds gives (5), since pairs of tuples of lengths $t,d-t$ each of total degree at most $k$ include every tuple of length $d$ and total degree at most $k$.

**Equality for general powers.** Write $N_j(a)=\binom{j+a}{j}$ for the dimension of polynomials of total degree at most $a$ in $j$ variables. The cases $d=0$ or $k=1$ are immediate. For $d=1$, translate the lowest exponent to zero and take
$$
           H^k=\sum_{i=0}^k c_i X^{e_i},\qquad 0=e_0<\cdots<e_k .
$$
At every root $x$ of $H$, the vector $(c_i x^{e_i})_i$ is killed by the rows $(e_i^j)_i$ for $0\le j<k$. The Vandermonde determinant shows the kernel is one-dimensional and the next row does not vanish on the vector. Thus all roots of $H$ are simple. The first entry $c_0$ is fixed, so the ratio of any two roots has order dividing $g=\gcd(e_1,\ldots,e_k)$. Conversely all $g$ rotations of one root are roots. Hence $H$ is a binomial.

Now let $d\ge2,\ k\ge2$ and suppose equality holds. The product bound at the end of the induction is strict for $0<t<d$, by taking total degree $k$ in each block. Hence $H$ has a full-dimensional irreducible factor. Put $S=\operatorname{supp}(H^k)$. Evaluation on $S$ gives an isomorphism from polynomials of degree at most $k$ onto $\mathbf C^S$. Indeed the Euler derivatives above have the evaluation matrix of the monomials, with columns scaled by the nonzero coefficients of $H^k$.

In particular any subset of $S$ lying in a $j$-dimensional affine flat has size at most $N_j(k)$, by restriction to the flat. On each $j$-face of the Newton polytope of $H^k$, (5) for its face polynomial gives at least that many terms. Thus there is equality on every face. By induction on $d$, each facet of the polytope of $H$ is a simplex carrying just its vertex terms.

Each pair of distinct facets of the dilated polytope lies on hyperplanes with equations $l_1=0,l_2=0$. Their union contains at most $N_d(k)-N_d(k-2)$ points of $S$, because the multiples of $l_1l_2$ already give a kernel of dimension $N_d(k-2)$. Their intersection therefore contains at least
$$
             2N_{d-1}(k)-N_d(k)+N_d(k-2)=N_{d-2}(k)
$$
points. Thus any two facets meet in a face of dimension $d-2$. Each simplex facet has exactly $d$ such faces and each belongs to exactly two facets, as seen by a transverse two-dimensional slice. There are exactly $d+1$ facets. The polytope is a simplex, for its polar after centering at an interior point has $d+1$ vertices.

It remains to exclude interior terms of $H$. Give a facet weight zero and its opposite vertex weight one by affine interpolation. If there are interior terms, let $0<a<1$ be the smallest positive weight. Write $H_0,H_a$ for the corresponding layers. Weights add in the power using $k$ times the affine constant. The layer of weight $a$ in $H^k$ is $k H_0^{k-1}H_a$, entirely interior. It has at least $N_{d-1}(k-1)$ terms. Indeed group the exponents of $H_a$ by cosets of the lattice generated by the $d-1$ edge vectors from one vertex of the chosen facet. Different groups give disjoint supports after multiplication. For a nonempty group, remove monomials from it and from $H_0$ and use these edge vectors as a lattice basis. Then $H_0$ becomes a linear polynomial with nonzero constant and all linear terms present. It is irreducible in the Laurent ring, so the independent derivative argument applies to the product with multiplicity at least $k-1$.

On the other hand, evaluation of polynomials of degree at most $k-2$ is onto on the points of $S$ outside any two distinct facets. In fact the intersection count above is exact by the affine flat bound, leaving exactly $N_d(k-2)$ points outside. A polynomial vanishing there gives, after multiplication by $l_1l_2$, a polynomial of degree at most $k$ vanishing on $S$, hence zero. The interior layer lies in a single hyperplane and so has at most $N_{d-1}(k-2)$ terms. This contradiction proves necessity. Conversely affine independence makes every degree-$k$ multinomial exponent distinct, giving equality.

## 3. Counting values with signed coefficients

First remove vanishing subsums. For a solution representing a positive integer, remove nonempty vanishing subsums repeatedly until no such subsum remains. The deleted terms together sum to zero. Conversely a representation on any subset whose complement can sum to zero extends to a representation of the original kind. Whether such a complement exists is a fixed condition on the subset and the allowed exponent domain. The empty complement is always permitted. Thus it suffices to treat a finite union of shorter lists subject to the condition that no nonempty subsum vanishes.

**Bounding the exponents.** In such a representation of an integer $0<y^k<q^B$, every exponent satisfies
$$
                          -C\le n_i\le B+C                      \tag{6}
$$
for a constant depending only on $q$ and the coefficient list. Here is a compactness proof. If either bound fails uniformly, take a contradicting sequence with the deviation tending to infinity. Order the exponents on a subsequence and pass further so every successive gap is constant or tends to infinity. Consecutive groups linked by constant gaps contribute a fixed nonzero rational multiple of a power of $q$, nonzero by the subsum condition. The last group dominates in the ordinary absolute value, giving the upper bound. In the valuation at any fixed prime dividing $q$, the first group eventually has strictly smaller valuation than all the others. Since the total is integral, this gives the lower bound. Either conclusion contradicts the corresponding deviation.

**Rank count.** Apply (4) to the remaining sum. On a coset containing a point with no vanishing subsum, equal directions may be combined and their coefficients cannot cancel. The surviving support is precisely the set of distinct rows of $M$. If its affine dimension is $d$, (5) gives $\binom{k+d}{k}\le m$ and hence $d\le s-1$. The rank of $M$ is at most $d+1\le s$. Select that many independent rows. The exponents in these rows determine the parameter $\mathbf u$, so (6) gives $O(B^s)$ possibilities. Summing over the finite list proves the upper bound.

**Counting each value only once.** We show the set of counted representatives is definable in Presburger arithmetic, which uses addition, order and integer constants. Every coset in (4) is definable by its linear parametrization. The signs and equalities of exponential sums with fixed rational coefficients and integral affine exponents are also definable. For this, order the finitely many exponents by cases. If the largest exceeds the next by a sufficiently large fixed constant, its coefficient gives the sign. Otherwise fix the gap, which has finitely many possibilities, and merge the two terms. Induct on the number of terms, deleting zero coefficients. This also handles the comparison with $q^B$, zero subsums and equality between two different representations.

Condition (6) makes integrality definable as well. Choose $C$ integral and $D>0$ clearing the coefficients. Test
$$
                  \sum_i D c_i q^{n_i+C}\equiv0\pmod{D q^C}.
$$
The powers of $q$ with nonnegative exponents are eventually periodic modulo any fixed integer by iteration on a finite set. This test is therefore Presburger. A rational $k$-th root of an integer is integral. Thus the coset test, sign and integrality conditions impose exactly the required power condition.

Order the finitely many representation types, and within each use lexicographic order on the remaining exponent tuples. Keep a tuple precisely when no earlier admissible tuple has the same value. This too is a Presburger formula. Each fiber is finite by (6), and its size is the desired count, using one type for each choice of surviving subset and coefficient list. Shift the exponent coordinates by $C$ to make them nonnegative. By [Woods, Theorem 1.10](https://arxiv.org/pdf/1211.0020#page=3), these counting functions are piecewise quasi-polynomial. In one parameter this gives an eventual quasi-polynomial. Adding finitely many such counts preserves the property.

**Sharpness.** Expand
$$
                       \left(D\sum_{j=1}^s q^{n_j}\right)^k
$$
with $0\le n_1<\cdots<n_s<B/k-C_0$. There are $\binom{k+s-1}{k}$ formal terms, with positive coefficients. Choose the integer $D$ large enough to split one coefficient into positive integer summands to reach exactly $m$ terms, allowing repeated exponents. The resulting coefficient list is fixed. With $C_0$ sufficiently large the values are below $q^B$, and the roots are distinct by uniqueness of base-$q$ expansion before multiplication by $D$. This gives $\gg B^s$ values and proves Theorem 1.

## 4. Ordinary digits

Choose the nonzero digits in order and use exponents $0\le n_1<\cdots<n_l<B$ for $l\le m$. These inequalities preserve definability, and representations are unique. In the case $q\nmid y^k$ impose $n_1=0$ before applying (4), so the constant term has direction zero. Consequently the rank is just the affine dimension $d\le s-1$. This proves both quasi-polynomial claims and the upper bounds in Theorem 2.

For $q>k!$, take the expansion in §3 with $D=1$. Every multinomial coefficient is at most $k!$, so it fits in one digit. Two distinct formal terms have equal exponents only on a proper linear hyperplane in the parameters. There are finitely many such hyperplanes. Even with $n_1=0$ they remain proper, because the total degree of each formal term is $k$. Discarding these hyperplanes leaves $\gg B^s$ tuples, or $\gg B^{s-1}$ with $n_1=0$. When there are no free parameters the choice $y=1$ works. This proves sharpness in this range. The square assertion follows from Theorem 3 and monotonicity in $m$.

## 5. Leading terms at the thresholds

We prove Theorem 3. In the unrestricted case put $h=r$, and for the case $q\nmid y^k$ put $h=r-1$. If $h=0$, the power has just one nonzero digit at position zero, giving the asserted exact count. Suppose $h\ge1$. By the proof in §§3–4 every family of rank below $h$ contributes $O(B^{h-1})$ values. For a family of rank $h$, the support in (4) has affine dimension $r-1$. Indeed in the unrestricted case it has dimension at least $r-1$ by the rank, and in the restricted case the zero direction is present. Bound (5) now forces exactly $m_{k,r}$ terms, with every original digit direction distinct. By the equality case of Lemma 4 the root on this coset has the form
$$
                      \sum_{i=1}^{r} b_i\mathbf T^{\mathbf v_i}
$$
with affinely independent $\mathbf v_i$. All sums $\sum_i\nu_i\mathbf v_i$ for the tuples of (1) are distinct. Hence positivity of the original coefficients gives $b_i^k>0$ and $b_i^{k-1}b_j>0$ for $i\ne j$. Changing the overall sign if necessary for even $k$, all $b_i>0$.

The coefficients $b_i$ lie in $\mathbf Z[1/q]$, by comparison of the pure powers with the digits. Write $b_i=a_i q^{u_i}$ with $a_i$ a positive integer not divisible by $q$ and $u_i\in\mathbf Z$. Comparing each multinomial term with its original digit shows that $P_\nu(\mathbf a)$ is a single nonzero digit times an integral power of $q$. Such an exponent cannot be negative since the number is integral and the digit is strictly below $q$. Also $q^k\nmid a_i^k$, because $q\nmid a_i$. Thus $a_i^k\le(q-1)q^{k-1}<q^k$ and $a_i<q$, even in composite bases.

At an input the root is
$$
                      y=\sum_i a_i q^{z_i},\qquad
                   z_i=u_i+\mathbf v_i\cdot\mathbf u .
$$
Ties between two positions occur on fixed proper affine hyperplanes and contribute $O(B^{h-1})$ points. Indeed $h$ independent original digit exponents determine the parameter $\mathbf u$ by a fixed affine map, and these exponents are in $[0,B)$. Outside the ties, sort the positions in increasing order and relabel the digits. The first position is nonnegative, since a negative first position would contradict integrality after multiplication by $q^{-z_1}$ and reduction modulo $q$. Every position is less than $B/k$ by positivity. In the restricted case one needs $z_1=0$ and $a_1^k<q$, as $q\nmid y^k$ and $a_1^k$ has just one nonzero digit.

Consequently up to $O(B^{h-1})$ exceptions all roots arise from the lists in (1), with $h$ ordered positions free below $B/k$. This gives the upper bounds with the coefficients in (2).

Conversely take any allowed digit list. Choose strictly increasing nonnegative positions below $B/k-2$, with the first fixed at zero in the restricted case. For each list there are
$$
             \frac{(B/k)^h}{h!}+O(B^{h-1})
$$
choices. The root is less than $q^{B/k}$ since it has digits below position $B/k-2$. The single digits contributed by the $m_{k,r}$ products in the power have positions $\sum_i\nu_i z_i+c_\nu$, where $c_\nu$ are fixed nonnegative integers. Discard collisions between these positions. Each is a proper affine equation, even with $z_1=0$, since distinct tuples have distinct coefficient vectors of equal total degree $k$. This costs $O(B^{h-1})$ choices. Every remaining power has exactly $m_{k,r}$ nonzero digits. All these roots are distinct by the uniqueness of their digit expansions. This proves both formulas and the assertion about the roots.

## 6. The leading coefficient for a prescribed signed sum

For $m=m_{k,r}$, the top coefficient of $N_{\mathbf c}$ can be computed without knowing the cosets from the grid theorem. For nonzero rationals write $u\sim v$ if $u/v\in q^{\mathbf Z}$. Keep signs in this relation. Let $\mathcal A$ be the set of ordered lists $\mathbf a$ of nonzero rationals with
$$
  1\le |a_i|<q,\qquad a_r>0,
$$
for which the multiset
$$
                  \{P_\nu(\mathbf a):\textstyle\sum_i\nu_i=k\}    \tag{7}
$$
coincides with the multiset of the $c_j$ modulo $\sim$. This set of lists is finite and computable. For each pure term and each $c_j$ the condition $1\le |c_j| q^u<q^k$ leaves just $k$ integer choices of $u$ to test for rational $k$-th roots of $c_j q^u$.

For a list in $\mathcal A$, let $D$ clear the denominators of the $a_i$, and let $D'$ be its part coprime to $q$. Put $\ell=\operatorname{ord}_{D'}q$, using $\ell=1$ if $D'=1$, and define
$$
      \rho(\mathbf a)=\frac{1}{\ell^r}
         \#\left\{0\le u_1,\ldots,u_r<\ell :
                  \sum_i D a_i q^{u_i}\equiv0\pmod{D'}\right\}.
$$
**Theorem 5.** With either integral or nonnegative exponents in the definition of $N_{\mathbf c}$, one has
$$
           N_{\mathbf c}(B)=
               \frac{B^r}{k^r r!}\sum_{\mathbf a\in\mathcal A}\rho(\mathbf a)
                    +O_{\mathbf c,q,k}(B^{r-1}).                  \tag{8}
$$
In particular the count has degree $r$ precisely when some list passes the congruence test. For integral coefficients every list has $\rho=1$, since a rational $a_i$ with $a_i^k\sim c_j$ has denominator supported on primes dividing $q$.

**Proof.** In §3 deletion of even one term leaves fewer than $m_{k,r}$ terms and so contributes $O(B^{r-1})$ values, with the empty case contributing none. The same bound holds for ranks below $r$. At rank $r$, equality in (5) again forces a root on exactly $r$ affinely independent terms, all degree-$k$ multinomial sums of exponent vectors distinct. None of the $m_{k,r}$ directions on the right can coincide. The exponent vectors of the root are linearly independent since the rows of the parameter matrix have rank $r$ and are sums of those vectors with multiplicities.

Absorb powers of $q$ from the root coefficients into the positions. Sort the resulting integral positions $z_i$. Use the root giving $y>0$ at the input, choosing the sign for even $k$. Each candidate root is now $\sum_i a_i q^{z_i}$ for a list satisfying the normalization and matching conditions except possibly $a_r>0$, since each term of its $k$-th power must match one original term up to a power of $q$. By comparison of the pure terms with the corresponding exponents in (6), the positions lie in $[-C',B/k+C']$ with $C'$ fixed. Discard positions near either endpoint and tuples with any successive gap below a fixed large constant. These cost $O(B^{r-1})$ values by direct counting since even allowing both top signs there are only finitely many lists. On the remaining tuples $a_r>0$ by dominance, so the list lies in $\mathcal A$. We may thus take the positions in
$$
                       C''<z_1<\cdots<z_r<B/k-C''
$$
with all gaps at least $C''$.

Conversely any such tuple with a list in $\mathcal A$ gives a positive root less than $q^{B/k}$ for sufficiently large fixed $C''$, by dominance of the leading term. Matching (7) to the original terms supplies the desired representation of its $k$-th power, even with nonnegative exponents since the shifts are fixed. The root is integral just when the congruence defining $\rho$ holds on its positions. The part of $D$ supported on the primes of $q$ is absorbed by $q^{z_1}$ once $C''$ is large enough. This description also shows independence of the choice of clearing denominator.

These roots are distinct over all lists and separated tuples. Indeed by normalization and finiteness of the alphabet, the absolute difference of two unequal leading terms is at least a fixed positive multiple of $q^{\max(z_r,z'_r)}$. To see the separation, equal positions have a fixed finite set of possible nonzero coefficient differences. At different positions the smaller term has magnitude at most $(\max|a_i|)/q<1$ times the larger positional power. The tails cannot compensate this difference when $C''$ is sufficiently large. Cancel equal leading terms and repeat.

Each prescribed vector of residues modulo $\ell$ gives $(B/k)^r/(\ell^r r!)+O(B^{r-1})$ sorted separated tuples. For example partition the position interval into successive blocks of length $\ell$. Repeated blocks, bounded gaps and endpoint losses contribute $O(B^{r-1})$, and every choice of $r$ distinct full blocks supplies one tuple in the prescribed residues. This proves (8).

For example for squares in base 2 the signed list of coefficients $(1,1,-1)$ gives the single normalized root list $(-1,1)$, corresponding to squares of differences. The main term is $B^2/8$. Dividing all three coefficients by 9 leaves $(-4/3,4/3)$ as the normalized list. The two positions must now have the same parity, so the main term becomes $B^2/16$.

## 7. Verification and scope

[SparseCounts.lean](../lean/SparseCounts.lean) checks the triangular bound from the vertex and edge inequalities, including the equality case at the level of those inequalities. It formalizes the two one-digit tests in base 29, proves the partition of all admissible lists into three disjoint families, and counts them for every positive length to obtain (3). The grid input, geometry, definability and asymptotic counts are written arguments.

[sparse_counts.py](../scripts/sparse_counts.py) checks (5) and its equality case in 576 Laurent polynomial powers including 265 with sign cancellation. It compares exact square counts with the digit construction in seven bases and tests higher powers and signed examples. Among odd roots below $2^{20}$ it found only 1 and 3 giving cubes with at most four nonzero bits. For instance among the 1,898 squares below $2^{46}$ with six nonzero binary digits, 1,240 arise from the construction with three digits. The asymptotic does not imply equality at a finite cutoff.
