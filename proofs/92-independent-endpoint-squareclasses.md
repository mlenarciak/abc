# Squareclasses on the 11-adic branch

Let $P_i=(a_i:b_i)$ be distinct rational slopes in primitive integer coordinates, $H_i=\max(|a_i|,|b_i|)$ and $B_i=\log H_i$. Take any fixed number $k\ge1$ of slopes with
$$
 B=\min_i B_i\to\infty,\quad \max_i B_i\le K B,\quad
      v_{11}(a_i-\beta b_i)\log11\ge2 B_i-o(B),                    \tag{1}
$$
where $K$ is fixed and $\beta\in\mathbf Z_{11}$ is algebraic of degree at least three. In particular we may take the octic root of [Note 25](25-prescribed-linear-powers.md) with $\beta\equiv2\bmod11$. Every $b_i$ is an 11-unit eventually by primitivity.

**Theorem.** For the octic root, the following $4k$ classes in $\mathbf Q^\times/\mathbf Q^{\times 2}$ are linearly independent over $\mathbf F_2$ for all sufficiently large tuples, even in the quotient by any fixed finitely generated subgroup:
$$
        a_i b_i,\qquad b_i(a_i-b_i),\qquad b_i(a_i+b_i),
                      \qquad a_i^4+b_i^4\qquad (1\le i\le k).       \tag{2}
$$
In particular, writing $a_i^4+b_i^4=D_i h_i^2$ with $D_i$ squarefree and positive, no nonempty subset of the $D_i$ has product in a prescribed finite set of squareclasses. Two distinct such rows cannot have the same kernel, **even if the kernel is subpower in height**. The common-divisor estimate of [Note 88](88-common-divisors-at-eleven.md) alone permits this last possibility.

More generally, for each $i$ take a fixed nonconstant squarefree integral binary form $F_i$ of even degree $2r_i$ with $F_i(\beta,1)\ne0$. Then for fixed $\Delta\in\mathbf Z\setminus\{0\}$ the equation
$$
                         \Delta\prod_i F_i(a_i,b_i)=y^2,
                         \qquad y\in\mathbf Z                       \tag{3}
$$
cannot hold on a sequence satisfying (1). To obtain (2), take a nonempty product of the displayed classes. Omit unused rows and remove even powers of the linear factors in each row. Each used row retains a nonconstant squarefree form of even degree. Indeed the three paired factors have independent parities on $a_i,a_i-b_i,a_i+b_i$, and the quartic shares no factor with these or $b_i$. The fixed subgroup of squareclasses is finite. Multiplication by a signed squarefree representative turns any forbidden relation into (3), since a rational square root of an integer is integral.

The bounds are ineffective. The theorem does not put an individual power lower bound on $D_i$.

## 1. The two-row argument for the quartic

Here both $F_i(X,Y)=X^4+Y^4$, and we write $f(T)=T^4+1$. Suppose $B_1\le B_2$. Choose $L_2=2$ and $L_1$ nearest to $2B_2/B_1$, fixing this bounded integer on a subsequence. Use all monomials of bidegree $(L_1,L_2)$ in the two pairs, together with the extra entry
$$
                           y b_1^{L_1-2} b_2^{L_2-2}.
$$
There can be no fixed linear relation among these integer entries infinitely often. Without the extra entry this follows from Note 88. Otherwise divide through by $b_1^{L_1}b_2^{L_2}$ and square the relation expressing the extra entry. The polynomial $\Delta f(T_1)f(T_2)$ is not a square over the algebraic closure, so clearing denominators gives a nonzero bihomogeneous relation ruled out by the same result.

Put $A=L_1 B_1+L_2 B_2$. At infinity every coordinate has log absolute value at most $A+O(1)$. At 11 replace the first block by the monomials in $a_i-\beta b_i,b_i$. Their total savings balance the real costs of that block to leading order, since the mean translated exponent is $L_i/2$ in each pair.

For the extra entry use the analytic square root of $\Delta f(T_1) f(T_2)$ near $(\beta,\beta)$ in a fixed finite extension of $\mathbf Q_{11}$. Its constant term is nonzero and its Taylor coefficients are algebraic. One of the two branches gives $y/(b_1^2 b_2^2)$ at $T_i=a_i/b_i$. Pass to a fixed sign. Subtract the Taylor polynomial through separate degrees $L_i$, multiplied by $b_1^{L_1}b_2^{L_2}$. These are first-block terms. This triangular change is invertible. The extra coordinate contributes at most
$$
       A-2\min_i (L_i+1)B_i+o(B)
        \le |L_1B_1-L_2B_2|-2B_1+o(B)
        \le -3B_1/2+o(B)
$$
to the product log. [Schlickewei’s Subspace Theorem, Bilu, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5) now forces the excluded relation, since all coordinates have logarithmic height $O(B)$. This proves the claimed two-row case.

## 2. A matrix for each growth rate

For more rows there can be cross-ratio relations. We prove independence in a smaller set of coordinates that accounts for them. Take limits $B_i/B\to u_i$ on a subsequence. Group the equal values as $u_g$ and write $I_g$ for the rows of group $g$. Take $M_g$ to be the single column $(a_i,b_i)^{\mathsf t}$ for a singleton group, or the matrix consisting of the first two columns of the group otherwise.

Any two distinct columns in a group have a nonzero integer determinant of log absolute value at most $2u_g B+o(B)$. Its valuation at 11 times $\log11$ is at least $2u_g B-o(B)$, by (1). By Cramer’s rule, after cancelling these common powers of 11, every column has the form
$$
             (a_i,b_i)^{\mathsf t}=M_g c_i,\qquad h(c_i)=o(B),       \tag{4}
$$
where $h$ denotes logarithmic height of the rational coordinates. The $c_i$ in any group are projectively distinct.

We use the subsequence field of [Note 89, §1](89-endpoint-sparse-multiples.md#1-small-coefficients-and-independent-coordinates). Extract so that each rational polynomial in all input sequences, including $y$ and the $c_i$, either vanishes eventually or is eventually nonzero. Let $\mathcal K$ be generated by the entries of all $c_i$ over $\mathbf Q$. Its elements have height $o(B)$. Rational sequences independent over $\mathcal K$ stay independent on adjoining any fixed number field, since a rational basis of that field stays independent over the field of rational sequences by evaluation on a tail.

For any $r$ rational sequences $Y_j$ independent over $\mathcal K$, with heights $O(B)$ and a common denominator of log size $o(B)$, and any basis of linear forms at each of infinity and 11 over $\mathcal K$ with fixed algebraic constants adjoined, we have
$$
                    \sum_{v=\infty,11}\sum_{j=1}^r
                            \log |L_{v,j}(Y)|_v \ge -o(B).           \tag{5}
$$
Use the coefficient enlargement in Note 89 with one detail. Expand the coefficients on a fixed rational basis of the number field and take the spaces of products of the resulting **rational** small coefficients. A rational basis of each space stays independent over the algebraic constants. Consequently the products of the linear forms by basis elements from the preceding space are independent fixed algebraic linear forms on the enlarged rational vector, by the same substitution argument. This permits the two-place rational-vector theorem with the chosen 11-adic embedding. The height costs and contradiction are unchanged. In dimension one the product formula suffices.

**Matrix lemma.** No nonzero polynomial over $\mathcal K$, homogeneous separately in the entries of each whole matrix $M_g$, vanishes in the sequence field.

Fix a multidegree $(d_g)$, take the $\mathcal K$-space of all such forms and quotient by its kernel of evaluation $I$. Say the quotient has dimension $r$. In a monomial basis the coordinates have real log absolute value at most $A B+o(B)$ with $A=\sum_g u_g d_g$. At 11 use the translated variables $X-\beta Y,Y$ on each column $(X,Y)^{\mathsf t}$. A monomial using $j_g$ factors of the first form in group $g$ has weight $w=\sum_g u_g j_g$ and log absolute value at most $-2w B+o(B)$. By (5) every translated monomial basis $\mathcal B$ of the quotient satisfies
$$
                           2\sum_{\mathcal B} w\le r A .             \tag{6}
$$
Here and below we extend scalars to a splitting field of $\beta$ when taking bases. One may use any independent complementary form in place of $Y$. To see this, expand the complementary forms in the original two. In the multilinear expansion of a nonzero basis determinant at least one determinant is nonzero, and none of its weights decreased. The inequality for the original pair implies the one for the new pair.

The inequality holds for each conjugate of $\beta$ by applying a field automorphism to the basis, which preserves independence since $I$ is defined over $\mathcal K$. Take first and second forms arising from two distinct conjugates. Swapping them replaces $w$ by $A-w$. Thus equality holds for every basis made from their monomials.

This forces $I$ to be homogeneous for the indicated weights. Indeed, expand a monomial in one such quotient basis. It can replace any basis element having nonzero coefficient in that expansion, so equality of total weights forces each such term to have its own weight. The differences between monomials and these expansions span the kernel. A monomial equal to zero in the quotient is itself weight homogeneous.

Embed the countable field of sequences and the algebraic constants into $\mathbf C$. A common linear change and rescaling of the forms for three distinct conjugates makes them $X,Y,X-Y$. On the group variables put
$$
 H_g=\sum (X\partial_X-Y\partial_Y),\qquad
 E_g=\sum X\partial_Y,\qquad F_g^*=\sum Y\partial_X ,
$$
summing over the columns. For the pairs $(X,Y),(X-Y,Y),(X,X-Y)$, weight homogeneity implies that the complexified kernel is stable under
$$
      \sum_g u_g H_g,\qquad
      \sum_g u_g(H_g-2F_g^*),\qquad
      \sum_g u_g(H_g+2E_g).
$$
Take differences and commute with the first operator. Since $[H_g,E_g]=2E_g$, $[H_g,F_g^*]=-2F_g^*$ and different groups commute, this gives stability under $\sum u_g^j E_g,\sum u_g^j F_g^*$ for every $j\ge1$. The Vandermonde matrix for $j=1,\ldots,\#\{g\}$ is invertible because the $u_g$ are distinct and nonzero. Thus each $E_g,F_g^*$ separately preserves the kernel.

On the fixed multidegree these operators are nilpotent. Exponentiating gives invariance under both elementary unipotent groups, hence independent left $\mathrm{SL}_2(\mathbf C)$ actions. The common zero set contains the embedded tuple. Its orbit in each projective matrix space is open dense. A singleton column sweeps out the projective line, and every nonsingular two-column matrix is reached up to a scalar by matching determinants. The product orbit forces every form in the kernel to be zero. This proves the lemma.

## 3. Excluding the square root

Write $(X_i,Y_i)^{\mathsf t}=M_g c_i$ in the formal variables of each matrix and put $R_g=\sum_{i\in I_g}r_i$, $R=\sum_g R_g$. Use all monomials of degree $L$ in each whole matrix as the first block of integer entries. For the second block take $y$ times all monomials of degree $L-R_g$ in each whole matrix.

Here $L$ is a sufficiently large fixed integer. The two blocks together are independent over $\mathcal K$. A dependence involving the second block, after squaring, would make $\Delta\prod_i F_i(X_i,Y_i)$ a square in the rational function field in the matrix entries, by the matrix lemma. Its linear factors over an algebraic closure are all distinct up to scaling. Within each group, proportional factors for two different rows would force their $c_i$ to be proportional, and different groups use disjoint variables. A dependence within the first block alone is also excluded by the lemma.

At infinity all displayed entries have log absolute value at most $LB\sum_g u_g+o(B)$ by (3). At 11 translate all top variables as above. In degree $m_g$ on group $g$, the mean top degree is $m_g/2$ by symmetry. Thus the product logs on the first block cancel to leading order. Since $|y|_{11}\le1$, the mean two-place log cost on the second block is at most $B\sum_g R_g u_g+o(B)\le KRB+o(B)$.

Put $d=\lfloor L/(4k)\rfloor$ with $L\ge16(R+k)$. For top degree $j_g\le L/2$ in group $g$, select a basis of bottom polynomials of degree $m=L-R_g-j_g$ containing all products of
$$
                      \prod_{i\in I_g}Y_i^d
$$
by bottom monomials of degree $m-d|I_g|$. These products are independent and can be completed by ordinary monomials. They account for the full space in a singleton and a fraction $(m-d|I_g|+1)/(m+1)\ge1/8$ in a two-column group, since $m\ge3L/8$ and $d|I_g|\le L/4$. The operations use small coefficients and keep the previous upper estimates to within $o(B)$. At least half the monomials satisfy the top degree cutoff in each group by symmetry. Taking products across groups gives a selected fraction at least $16^{-k}$ in the second block.

For those entries use (3) and take a fixed local sign on a subsequence in
$$
       y=\prod_i b_i^{r_i}\sqrt{\Delta\prod_i
                 F_i\!\left(\beta+\frac{a_i-\beta b_i}{b_i},1\right)} .
$$
The square root has a nonzero constant term on this disk. Use its series through total degree $d$. Every selected multiplier contains $\prod_i Y_i^d$, so all denominators clear. The truncation after multiplication belongs to the first block because it adds degree $R_g$ in each group. Subtract it at 11 from the selected entry. This is an invertible triangular operation. The 11-adic log size improves by at least $2(d+1)B-o(B)$, by (1) and the analytic remainder estimate on a fixed smaller disk. Choose $L$ large enough that $2(d+1)16^{-k}>KR$. The total product log is then negative by a fixed multiple of $B$, contradicting (5). This proves (3).

## 4. How many small kernels can occur

Fix a band of heights $X\le H\le X^K$ with (1) uniform as $X\to\infty$. Write $\pi_1(Y;8)$ for the number of primes up to $Y$ that are $1\bmod8$. For every sufficiently large $X$ and every $Y\ge2$,
$$
       \#\{\text{rows in the band with }D\le Y\}
                     \ \le\ \pi_1(Y;8)+O(Y^{8/9}).                 \tag{7}
$$
This bound counts distinct slopes. Only the cases of (3) with at most six rows and $\Delta=1$ are needed. They hold uniformly for the band by contradiction and subsequence extraction. Every odd prime of $D$ is $1\bmod8$ since the slope has order eight modulo that prime. The kernels are distinct.

First count $D$ divisible by a prime $p>Y^{2/3}$. We may take $Y\ge 3$, since the kernels are distinct and smaller $Y$ contributes $O(1)$. Thus $p$ is odd. Its other factor $r$ is at most $Y^{1/3}$. Assign one such row per prime to the main term. All additional rows number at most $\binom{\lfloor Y^{1/3}\rfloor}{2}$. Indeed no pair of different $r$ can occur under two different primes. Four such rows would have square product.

For the other $D$ write $D=rs$ with $r,s\le Y^{2/3}$. One factor can be 1. Take a prime in $[Y^{1/3},Y^{2/3}]$ if present, or multiply primes until first reaching $Y^{1/3}$ if $D$ exceeds $Y^{2/3}$ and all primes are smaller. Choose one factorization for each $D$ and draw an edge from $r$ on the left to $s$ on the right. The simple bipartite graph has no cycles of length four or six, since the product of the edge labels on a cycle is a square. With $v\le2Y^{2/3}$ vertices and $e$ edges, a nonempty graph has a nonempty subgraph of minimum degree at least $e/v$ by iteratively deleting vertices of smaller degree. For $e/v\ge2$, paths of length three without backtracking from one vertex in this subgraph reach at least $(e/v)(e/v-1)^2$ distinct vertices by the cycle exclusions. This gives $e=O(v^{4/3})$, also true for $e/v<2$. This proves (7). More generally, excluding cycles through length $2s$ for fixed $s\ge3$ gives the same proof with exponent $(2/3)(1+1/s)$.

For another consequence suppose a family of $M\to\infty$ rows satisfies (1) uniformly in such bands. The rank $r$ of the quartic squareclasses, even after quotienting by a fixed finitely generated subgroup, satisfies $r/\log M\to\infty$. For each fixed $s$ all products over subsets of size $s$ are eventually distinct modulo squares and that subgroup, since any collision would give a relation on at most $2s$ rows. Thus $2^r\ge\binom Ms$ and $s$ is arbitrary.

## 5. Selecting one row at each depth

On the branch $\beta\equiv2\bmod11$ one can select a primitive row at every sufficiently large exact depth $j$, with
$$
     2b_j<a_j<3b_j,\qquad (a_j b_j,66)=1,\qquad
                  H_j=a_j=11^{j/2+o(j)} .                           \tag{8}
$$
This allows a subpower loss in depth. For *any* selection satisfying (8), and any prescribed positive $Y(H)=o(\log H\log\log H)$, a density-one set in the selection, counted by height, satisfies
$$
              D_j>Y(H_j),\qquad h_j\le\sqrt2\, H_j^2/\sqrt{Y(H_j)}.  \tag{9}
$$
For instance take $Y(H)=\log H\,(\log\log H)^{1-\eta}$ with fixed $\eta>0$. There is no assumption on the primes in the square part.

For existence take the lattice $\Lambda_j$ of integer pairs with $11$-adic depth at least $j$. Its determinant is $11^j$. The shortest Euclidean length is $11^{j/2+o(j)}$. The upper bound follows by pigeonholing the residues of $a-\beta b\bmod11^j$ in a square of side $\lceil11^{j/2}\rceil$. For the lower bound a fixed power improvement would violate the Subspace Theorem with coordinate forms at infinity and $a-\beta b,b$ at 11. Indeed the product is at most the squared length times $11^{-j}$. Primitive reduction cannot increase the product. On any fixed rational line the valuation is at most the base-11 logarithm of the length plus a constant because $\beta$ is irrational, contradicting depth $j$.

A shortest lattice vector extends to a lattice basis since it is primitive in the lattice. Reduce the parallel component of the other vector to at most half the first length by subtraction. Its perpendicular component has length $11^j$ divided by the first length. Thus $66\Lambda_j$ has covering radius at most $11^{j/2+o(j)}$. Choose an integer $r\equiv1\bmod6$ of exact depth $v_{11}(r-\beta)=j$. The coset $(r,1)+66\Lambda_j$ preserves this depth and the unit conditions. Approximate a point in the direction $(5,2)$ far enough inside the open cone $2b<a<3b$, taking a sufficiently large constant times the covering radius. Dividing by the common gcd, prime to 66, keeps the depth and the cone. The shortest-vector lower bound applies after this division too. This proves (8).

There are $\sim2\log X/\log11$ selected rows up to height $X$, directly by (8), without assuming monotone heights. In the band $e^{W/2}\le H\le e^W$ the failing rows in (9) have $D\le o(W\log W)$ uniformly. By (7) there are $o(W)$ such rows. Here one only needs $\pi(t)\ll t/\log t$, which follows by bounding the product of primes in $(m,2m]$ by $\binom{2m}{m}\le4^m$ and summing dyadic intervals. Sum the bounds for $W=\log X,(\log X)/2,\ldots$ down to any fixed sufficiently large cutoff. The geometric series gives $o(\log X)$ failures, proving (9).

## 6. Checks and limits

The [exact computation](../scripts/endpoint_squareclasses.py) chooses one row from each of 205 selected levels through depth 256 and calculates Legendre symbols at 865 primes through 12,391, all prime to the tested integers. The sign matrix over $\mathbf F_2$ has rank 825, comprising the 820 entries of (2) and the five primes $2,3,11,13,29$. Any square product would give the zero sign vector, so this is a finite independence certificate without factoring the quartics. The same script tests 32 terms of the local square root and gives two rows sharing a kernel when the second leaves the prescribed branch. The [Lean inequalities](../lean/EndpointSquareclassWeights.lean) check the two-row margin, the selected fraction in a two-column group, the product saving and the graph exponent comparison. The matrix lemma and the Diophantine approximation results above are written proofs.

For comparison, when $D=H^{o(1)}$ varies through unrestricted squarefree integers, the 11-adic Taylor expansion for a single $h$ involves the varying coefficient $1/\sqrt D$. Small height of $D$ alone does not place these coefficients in a fixed number field. The fixed multiplier in (3) is essential to the proof given here.
