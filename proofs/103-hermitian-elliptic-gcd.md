# Pointwise bounds for parts of an elliptic gcd on Gaussian twists

Let $D_1,D_2>0$ be squarefree integers. Write $E:y^2=x^3+x$, with Gaussian action by $\mathcal O=\mathbf Z[i]$, and take nontorsion points $P_j\in E_{D_j}(\mathbf Q)$ on $E_D:y^2=x^3+D^2x$. Write
$$
 R_j=(x(P_j)/D_j,y(P_j)/(D_j\sqrt{D_j})),\qquad
 H=\widehat h(R_1)+\widehat h(R_2),\qquad
 x([n]P_j)=A_{n,j}/d_{n,j}^2
$$
with the fractions in lowest terms, $d_{n,j}>0$, and $\widehat h=\frac12h(x)+O(1)$. Assume the real points $R_1,R_2$ are independent modulo torsion over $\mathbf Z$. This is automatic for distinct kernels by the two quadratic characters. Write $G_n=\gcd(d_{n,1},d_{n,2})$.

Call a prime $q$ good if $q\nmid 2D_1D_2$. At such a prime write $\chi_j=(D_j/q)$. Our first bound is uniform in $n$, the points and the squarefree kernels.
$$
 \boxed{\displaystyle
 \sum_{\substack{q\equiv3\bmod4\\\text{or }q\mid 2D_1D_2}}
           v_q(G_n)\log q
       \ll \frac{H n^2}{(\log(2n))^{1/3}} .}                    \tag{1}
$$
The contribution of good split primes with $\chi_1\ne\chi_2$ is $O_\epsilon(H n^{1+\epsilon})$. Some full-rank split reductions with equal signs also admit the bound in (1). We give a pointwise criterion for them in terms of any fixed nonsingular binary Hermitian form. These estimates allow the prime $q$ and its multiplicity to vary without any upper cutoff.

The main step is interpolation on a set of order $p^3$ in $E[p]^2$ for a prime divisor $p$ of $n$. We construct equations of small height in a growing embedding. A height bound for proper intersections still applies when the equations have common components. To find an evaluation outside these intersections we use Gaussian division points of matrices preserving a Hermitian form up to scale. The number of available families gains two logarithms from Gaussian divisors of the determinants.

For a comparison, Silverman's [Theorem 3 and Example 2](https://arxiv.org/pdf/math/0407415#page=4) treat an elliptic gcd conditionally. Goel's [Corollary 1.5(a)](https://hexagonmath.org/pdf/2612.01095v1#page=4) uses a recently announced Vojta inequality. Our estimates use the classical height results specified in §4. The unrestricted pointwise problem remains open.

## 1. Local reduction and a Hermitian criterion

For elliptic-curve facts on divisors, multiplication, the Weil pairing, formal groups, torsion reduction and heights, we use [Silverman, *The Arithmetic of Elliptic Curves*, §§III.3–8, IV.6, VI.5, VII.2–4 and VIII.9](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf). We use $N\alpha=|\alpha|^2$ for the Gaussian norm.

The elementary bounds
$$
 |h(x(X))-2\widehat h(X)|\le (\log16)/3,\qquad
 H\gg1,\qquad
 \sum_{q\mid 2D_1D_2}v_q(G_n)\log q \ll H+\log(2n)              \tag{2}
$$
follow from doubling and the formal logarithm. In homogeneous abscissae, doubling is given by
$$
        (u:v)\longmapsto ((u^2-v^2)^2:4uv(u^2+v^2)).
$$
At an infinite place with $\max(|u|,|v|)=1$ the maximum on the right is between $1/2$ and $8$. Indeed if $|u^2-v^2|<1/\sqrt2$, the smaller input has modulus greater than $1/2$ and $|u^2+v^2|>1$. At odd finite places there is no loss. At two, if $u,v$ are units then $u^2-v^2$ and $u^2+v^2$ cannot both have valuation greater than one, and if one input is a nonunit the first output is a unit. Thus the loss at two is at most $\log 8$, giving a global lower error bound $-\log16$. Telescoping gives the first inequality of (2). The absolute lower bound for $H$ follows from the positive rational abscissae. Height at least $\log 3$ suffices, $x=1$ gives torsion and $2,1/2$ double to $9/40$.

For every prime dividing $2D_1D_2$ choose a coordinate with $q\mid 2D_j$. Write $v_q(q)=1$ and use the parameter $t=-x/y$ at the origin. At odd $q\mid D_j$, ramified inertia negates $R_j$, so $[2]R_j$ has depth at least $1/2$ in the formal kernel. At 3 multiplication by 3 raises this to at least one. At 2 a rational nonunit abscissa doubles to valuation at most $-3$, while a unit doubles to valuation at least three and doubles again to at most $-5$. Thus $[12]R_j$ has depth greater than $1/(q-1)$ in every case. The integral formal group preserves positive depth under multiplication, and above this threshold the formal logarithm is isometric. If $q\mid G_n$, the depth of $[n]R_j$ is $v_q(d_{n,j})+v_q(D_j)/2$. Multiplying by 12 cannot decrease it, and $[n]\big([12]R_j\big)$ has depth that of $[12]R_j$ plus $v_q(n)$. Sum over the disjoint assignments using the heights of the two rational abscissae of $[12]R_j$. This proves the final bound of (2). The same comparison at $[n]R_j$ gives the elementary bound $\log G_n\ll n^2H$.

The two real points are independent over $\mathcal O$ modulo torsion by adding and subtracting the complex conjugate of a relation. For distinct kernels the quadratic characters are distinct, which proves the initial independence by projection onto each character. The period lattice of $E(\mathbf C)$ is homothetic to $\mathcal O$ by stability under $i$ and principality. Thus $E[m]$ is a free line over $\mathcal O/(m)$. Every connected one-dimensional subgroup of $A=E^2$ is the kernel of a primitive Gaussian row. Indeed its tangent line contains a nonzero period, giving such a row, and the kernel is connected by completing the row to an invertible matrix. In particular a pair with independent coordinates lies on no torsion translate of an elliptic subgroup.

**Local labels.** Fix a good $q\mid G_n$ and an embedding above $q$. The reductions of $R_j$ have orders dividing $n$ and prime to $q$. For $q\equiv3\bmod4$ Frobenius acts on them by $\chi_j$ and negates $i$. Multiplying a coordinate by $i$ when its sign is negative places it in $E(\mathbf F_q)$. This group is cyclic of order $q+1$. The count follows by pairing $x,-x$ in the character sum. The smaller invariant factor divides $q-1$ by the Weil pairing, hence divides two, and there is only one nonidentity rational point of order two. For $q\equiv1\bmod4$ each rational twist has full rational 2-torsion and its group has order less than $4q$ by Hasse. Its order is therefore prime to $q$.

Lift both reductions uniquely to torsion of order prime to $q$, obtaining $V^0\in E[n]^2$. This uses étaleness away from the residue characteristic. Choose a generator $U_0$ of the Gaussian module $E[n]$, and write $V_j^0=[z_j]U_0$. The choices of generator differ by a unit. For $s$ a fixed nonzero integer, we will bound the contribution from
$$
                         N(z_1)+sN(z_2)=0\bmod n.
$$
We use the Gaussian norm on $\mathcal O$, also reduced modulo $n$. This condition is unchanged by a common unit, simultaneous conjugation or separate signs.

**Hermitian criterion.** More generally, fix a nonsingular form
$$
        \mathcal H(z_1,z_2)=aN(z_1)+cN(z_2)+2\Re(\tau z_1\bar z_2),
        \qquad a,c\in\mathbf Z,\quad\tau\in\mathcal O .
$$
The sum of $v_q(G_n)\log q$ over good primes for which $\mathcal H(z_1,z_2)=0\bmod n$ at some embedding is
$$
                 \ll_{\mathcal H} H n^2/(\log(2n))^{1/3}.
$$
It suffices to treat the diagonal condition after a fixed Gaussian matrix $M$ of nonzero determinant. If $a\ne0$, use $a\mathcal H=N(a z_1+\bar\tau z_2)+(ac-N\tau)N(z_2)$. Otherwise interchange the coordinates if $c\ne0$, or substitute $z_2+\tau z_1$ for $z_2$ to make the leading coefficient nonzero and include the inverse substitution in $M$. Only the forward congruence is needed. The rotated pair at an inert prime spans a cyclic subgroup, so its two Gaussian labels are integer multiples of one label. Consequently $2\Im(z_1\bar z_2)$ after rotation is zero modulo $n$. This is a nonsingular Hermitian form, and there are at most four rotations. Hence the criterion proves the good part of (1).

Suppose $n=bm$. Set $P=[b]M(R_1,R_2)$, $V=[b]M V^0$, and let $h_A(X)=\widehat h(X_1)+\widehat h(X_2)$. We have $H'=h_A(P)\asymp_M b^2H$ by the canonical metric and the inverse of $M$ up to a scalar. The pair $V$ lies on the diagonal norm congruence at level $m$, since $[b]U_0$ generates $E[m]$. The original pair $(R_1,R_2)$ minus $V^0$ has minimum formal depth $v_q(G_n)-v_q(n)\ge1$ in the two coordinates. Indeed the points and the prime-to-$q$ lifts are unramified, and the logarithm is isometric at integral positive depth for odd $q$. Gaussian endomorphisms preserve the filtration. Thus $P-V$ has minimum depth at least
$$
                          e_q=v_q(G_n)-v_q(m)\ge1 .             \tag{3}
$$
The added valuations cost at most $\log m$ after summation. Primes with $V=(O,O)$ cost $O(H'+1)$ in $\sum e_q\log q$, using (2) for the first coordinate of $P$, of field degree at most eight.

When $m=p$ is a sufficiently large prime, the remaining primes satisfy $q\ge p/4$, since $p$ divides an original reduction order and both are less than $4q$. We will show
$$
                         \sum_q e_q\log q
                  \ll_s H' p^2/(\log p)^{1/3}.                   \tag{4}
$$
All implied constants from now on may depend on $s,M$. Sections 2 through 8 prove (4). Sections 9 and 10 cover the complementary indices. Section 11 treats split primes by their annihilator ideals.

## 2. A small-height basis on the elliptic curve

Let $a\ge4$ be a power of two and write $d=a^2$. Let $t=-x/y$ at $O$. For $T\in E[a]\setminus\{O\}$, let $f_T$ have divisor $a[T]-a[O]$ and leading coefficient 1 at $O$ in $t$. Put $f_O=1$. Choose $s_T$ with
$$
      \operatorname{div}(s_T)=[a]^*([T]-[O]),\qquad
      s_T^a=f_T\circ[a],\qquad
      s_T(X)=t([a]X)^{-1}+O(1)
$$
for $T\ne O$, and $s_O=1$. The first divisor is principal by the dual isogeny on $\mathrm{Pic}^0$, since $[a]T=O$. The leading normalization gives the second equality. Thus Galois permutes these functions with their labels.

These functions, viewed as sections of $\mathcal O_E([a]^*[O])$, form a basis. Translation by $E[a]$ acts on each function by a character. Two equal characters would make the ratio descend through $[a]$, forcing a divisor $[T]-[T']$ with $T\ne T'$ to be principal. Thus the $d$ sections are independent, and the dimension is $d$ by Riemann–Roch. The complete system gives an embedding $\theta_a$. Write $\Theta_a$ for the product followed by Segre on $A$. Its degree on $A$ is $2d^2$, and on each curve $C\subset A$ is $d$ times the sum of the degrees of the two projections to $E$.

For points use the projective height $h_2$ with Euclidean norm at infinity and maximum norm at finite places. We claim uniformly over algebraic extensions that
$$
       d h_A(X)-O(1)\ \le h_2(\Theta_a X)
                       \le d h_A(X)+O(\log a).                   \tag{5}
$$
We give details, since a coordinatewise $O(d)$ error at torsion points would lose the estimate.

### 2.1. Simultaneous local bounds

For a family of functions $P(x)+yQ(x)$ use at each place the largest coefficient norm over all family members, taking the sum norm on each polynomial pair at infinity and the maximum norm otherwise. Include 1 in the maximum. All sums over places below use the usual absolute degree weights. The logarithm of this joint norm for the $f_T$, summed over the places, is
$$
                                  O(a\log a).                   \tag{6}
$$
Moreover in the expansion $f_T=t^{-a}(1+\rho_T t+\cdots)$, the joint affine height of the collection of $\rho_T/a$ is $O(\log a)$.

To see this, the coordinates of all nonidentity $a$-torsion points have simultaneous bounds polynomial in $a$ at infinity, are integral at odd primes, and satisfy $v_2(x)\ge-2,\ v_2(y)\ge-3$ at 2. At infinity use the fixed complex uniformization, in which the distance of a nonzero $a$-division point to the lattice is $\gg 1/a$, and the pole orders are two and three. At odd primes use the formal kernel and the fact that $a$ is a unit. At 2 a formal point of depth strictly greater than 1 is torsion-free by the logarithm. Tangent lines $-y+\lambda x+\mu$ at non-2-torsion points $U\in E[a]$ obey the same kind of joint bounds, by $\lambda^2=x([2]U)+2x(U)$ and $\mu=y(U)-\lambda x(U)$.

For $j=1,2,4,\ldots,a$, form the normalized function $F_j$ with divisor
$j[T]+[-jT]-(j+1)[O]$.
For $jT=O$ this is $j[T]-j[O]$. Start with $F_1=x-x(T)$, where $T\ne O$. With $U=[j]T$ the next function is
$$
 F_{2j}=\begin{cases}
  F_j^2 & U=O,\\
  F_j^2/(x-x(U)) & U\ne O,\ [2]U=O,\\
  F_j^2(-y+\lambda x+\mu)/(x-x(U))^2 & [2]U\ne O.
 \end{cases}
$$
These identities follow by the tangent divisor and leading coefficients. All quotients are polynomials $P(x)+yQ(x)$, since they have no finite pole. Reduction uses $y^2=x^3+x$, and the degrees are $O(j)$ by the pole order. At a finite place division by each monic polynomial cannot increase the Gauss norm. At infinity exact division of a degree $O(j)$ polynomial by a monic polynomial costs a factor at most $2^{O(j)}$ in sum norm, by multiplicativity of Mahler measure and the elementary coefficient bound in terms of roots. Thus the logarithmic joint bound at $2j$ is at most twice that at $j$ plus $O(j+\log a)$, giving (6). In normalized Laurent expansions the next-to-leading coefficient is doubled, with an added $\lambda$ only in the third case. This uses $x=t^{-2}(1+O(t^4))$, $y=-t^{-3}(1+O(t^4))$. The same joint tangent bounds prove the assertion about $\rho_T/a$.

It follows that there are constants $c_v\ge0$, with weighted sum $O(\log a)$, such that for $[a]X\ne O$
$$
 \max_T |s_T(X)|_v
       \le \exp(c_v)\max(1,|x([a]X)|_v)^{1/2}.                 \tag{7}
$$
Use the pole order $a$ of $f_T$, (6), and take $a$-th roots. The reverse bound without $\exp(c_v)$ follows from $s_O=1$ and $f_{(0,0)}=x^{a/2}$. At the poles, after normalizing the coordinates by $t\circ[a]$, all nonzero-labeled coordinates are roots of unity by the character action and the leading normalization at $O$. This proves (5) by (2), allowing $O(\log a)$ for the Euclidean norm.

### 2.2. Differentiating at small cost

Let $\partial$ be dual to the invariant differential $dx/(2y)$. For $T\ne O$ choose nonzero $U,V\in E[a]$ with $U+V=T$. Put $c_T=\rho_T/a$. Then
$$
       \partial s_T=-a\,s_U s_V+a(c_U+c_V)s_T .                  \tag{8}
$$
Indeed the divisor of $s_U s_V/s_T$ is the pullback of the principal divisor $[U]+[V]-[T]-[O]$. Hence this ratio descends through $[a]$, so the two sides have the same translation character. At the origin $s_T=1/(at)+c_T+O(t)$ and $\partial t=1+O(t^4)$. The principal parts agree there, hence at all points of $E[a]$. The difference is constant, and a nontrivial character forces it to be zero.

For a polynomial in the coordinates write $h_1$ for the coefficient height using sum norm at infinity and maximum norm at finite places. Differentiating a polynomial of bounded initial bidegree $j_0$ and coefficient height $h_0$, exactly $m$ times along either factor on the affine chart $s_O=1$, yields after homogenization a polynomial of bidegree at most $(j_0+m,j_0+m)$ with
$$
             h_1\le h_0+O_{j_0}\big(m\log(2a+2m)\big).           \tag{9}
$$
In each application of the product rule the coefficient norm grows by the joint coefficient bound in (8), and at infinity by at most a constant times the current degree in addition. Use (6) for the next-to-leading coefficients as proved there. Homogenize using $s_O$ and pair the two coordinate lists to obtain an ordinary homogeneous polynomial of degree $j_0+m$ in Segre coordinates. None of these operations increases the stated norms beyond this bound.

## 3. Rational interpolation on a norm congruence

Let $\mathcal T$ be the set of pairs in $E[p]^2$ whose Gaussian labels satisfy $N(z_1)+sN(z_2)=0\bmod p$. This set is Galois stable. Every automorphism acts on labels by a common unit, possibly followed by conjugation according to its action on $i$. Assume $p\nmid 2s$. The set $\mathcal T\subset E[p]^2$ has exactly $p^3+p^2-p$ elements. If $p$ is inert in $K=\mathbf Q(i)$, the norm on the residue field $\mathbf F_{p^2}$ has one preimage of zero and $p+1$ of each nonzero value. If $p$ splits, the norm on $\mathbf F_p\times\mathbf F_p$ is the product of the two coordinates, giving $2p-1$ preimages of zero and $p-1$ of each nonzero value. Both counts give the formula. When $z_2$ is a unit, the ratios $z_1/z_2$ satisfy $N(z_1/z_2)=-s$, and at most two are elements of the prime field. Thus the set contains $\gg p^3$ ordered bases of the ordinary two-dimensional torsion space.

Take the least power of two $a\ge4$ with $a^4\ge 4|\mathcal T|$, so that
$$
                            d=a^2\asymp p^{3/2}.                 \tag{10}
$$
There is a nonzero section $F$ of bidegree $(1,1)$ in the two $\theta_a$ embeddings which vanishes on $\mathcal T$, is Galois invariant as a rational function on the chart $s_O=1$, and has coefficient height
$$
                                h_1(F)\ll\log p .               \tag{11}
$$
Here is the rationality argument in detail. Let $L=\mathbf Q(E[a])$, a Galois field of degree $l\le a^4$ unramified outside 2 by good reduction. Its root discriminant is at most $2l$. Indeed at 2 the totally ramified extension of its maximal unramified subfield has degree $e$ and a uniformizer with Eisenstein polynomial $f$. The discriminant of the power basis is the norm of the derivative up to sign. In uniformizer units of valuation, $v(f'(\pi))\le e-1+e v_2(e)$, since the nonzero derivative terms have distinct valuations modulo $e$, including the leading one. This bounds the local different exponent and gives the asserted root discriminant bound.

The ring of integers of $L$ contains a rational basis of elements all of whose complex absolute values are at most $a^{O(1)}$. To see this, apply [Minkowski's second theorem, Theorem 6.3](https://www.renyi.hu/~balog/ACcourse/LectureNotesNew.pdf#page=37) in the Minkowski embedding with the body given by all absolute values at most one. The lattice covolume is $2^{-r_2}|\mathrm{disc}(L)|^{1/2}$, and the product of successive minima is at most $a^{O(l)}$. Every minimum is at least one by integrality of the norm. Thus more than half the dimension is spanned by integral elements with the claimed bound. Their pairwise products span $L$. Otherwise a nonzero functional $z\mapsto\mathrm{Tr}_{L/\mathbf Q}(\gamma z)$ would annihilate all products, leaving a totally isotropic subspace of dimension greater than $l/2$ for the nondegenerate pairing $(x,y)\mapsto\mathrm{Tr}(\gamma xy)$. This is impossible. The products still have the same polynomial bound.

For each Galois orbit of ordered labels $(T,U)$, take a rational basis of the fixed field of the stabilizer by tracing these small integers to that field and extracting a basis. For each basis element, put its conjugates into the corresponding coefficient slots in the orbit, with zeros elsewhere. These columns are independent even over $\overline{\mathbf Q}$ by separability, and give Galois-invariant sections because the normalized $s_T$ are permuted with their labels. All coefficients are algebraic integers with all archimedean absolute values $a^{O(1)}$.

Evaluate this rational basis at $\mathcal T$. By (5) and the uniform bounds on the basis change, the projective row heights are $O(\log a)$. The row span is rational since the projective evaluations are permuted by Galois. It has rank $r_0\le|\mathcal T|$ in $l'=a^4$ columns, and the largest primitive Plücker coordinate $B_0$ satisfies $\log B_0\ll r_0\log a$ by the minor bound. For completeness, take a basis matrix of the saturated integer row lattice. Its maximal minors are primitive by Smith normal form. Select a pivot block of determinant of absolute value $B_0$. Free-coordinate vectors with entries from zero through $\lfloor B_0^{1/(l'-r_0)}\rfloor$ give more than $B_0$ choices in the quotient by the pivot columns. A collision and Cramer's rule, using the maximal pivot determinant, give a nonzero integral kernel vector of maximum absolute value at most $l' B_0^{1/(l'-r_0)}$. This is polynomial in $a$. Returning to the original theta basis proves (11).

## 4. Controlling the height of proper intersections despite common components

We use the projective cycle height $h_2$ with the Fubini–Study metric at infinity and model metric at finite places, in the non-divided normalization for which the height of a point is as in (5). Two precise inequalities suffice.

* For an irreducible projective variety $Y$ of dimension $r$, its essential minimum $\mu_2(Y)$, defined by heights of a Zariski dense set, satisfies
$$
   \deg(Y)\mu_2(Y)\le h_2(Y)\le (r+1)\deg(Y)\mu_2(Y).
$$
See [Zhang's inequality in Checcoli–Veneziano–Viada, Theorem 2.2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/DF9F8952EB70A8C47D2C31C821AF6AC6/S2050509419000203a.pdf/the-explicit-mordell-conjecture-for-families-of-curves.pdf#page=14). In particular all these cycle heights are nonnegative.
* For a homogeneous equation $B$ of degree $j$ not identically zero on $Y$, with the divisor counted **with multiplicities**,
$$
            h_2(\operatorname{div}_Y B)
                   \le j h_2(Y)+\deg(Y)h_1(B).                  \tag{12}
$$
Indeed the [global induction formula, Gubler–Hertel, Theorem 3.1.13 and Remark 3.1.16](https://arxiv.org/pdf/1512.06574#page=38), with the last bundle $\mathcal O(j)$ and all others $\mathcal O(1)$, expresses the left side as the first term plus the sum of integrals of the logarithm of the norm of $B$. The positive local measures have mass $\deg Y$. The norm of $B$ is at most the sum norm of the coefficients at infinity and their maximum norm elsewhere. This proves (12) with **no dependence on ambient dimension**.

Define the sign product
$$
     F^*(X)=\prod_{\epsilon_1,\epsilon_2=\pm1}
                         F([\epsilon_1]X_1,[\epsilon_2]X_2).
$$
This is a nonzero polynomial section of degree four in $\Theta_a$, with $h_1(F^*)\ll\log p$, since $s_T(-X)=-s_{-T}(X)$ for $T\ne O$. Let $\mathcal D$ be its zero divisor, defined over $\mathbf Q$, and $\mathcal D'=[2]^*\mathcal D$. The latter also has a degree-four equation $G$ of height $O(\log p)$ in $\Theta_{2a}$. In fact $s_T^{(a)}([2]X)=s_T^{(2a)}(X)$ by the divisors and leading normalization. The corresponding coordinate sublist has no base point, as is also seen directly at the poles.

Let $\mathcal B$ consist of points with both coordinates nontorsion that lie on a component $C$ of $\mathcal D$ and on a **different** component of $\mathcal D'$. The set is finite and Galois stable. We prove
$$
                          \sum_{X\in\mathcal B}h_A(X)
                                       \ll d\log p.             \tag{13}
$$
By (5), the dense torsion points of $A$ have projective height $O(\log p)$ in both embeddings. Zhang's inequality gives $h_2(\Theta_a A), h_2(\Theta_{2a}A)\ll d^2\log p$. Applying (12) to each section bounds the total component heights with multiplicities in the respective embeddings by $O(d^2\log p)$. The same statement for $\mathcal D$ in $\Theta_{2a}$ follows from (5) since the essential minimum of a component increases by at most a factor of four and an additive $O(\log p)$, and its degree increases by a factor four. Use Zhang's inequality in both directions. The total degrees are $O(d^2)$.

For each relevant $C$ let $m_C$ be its multiplicity in $\mathcal D'$, zero if absent. We therefore have, summing once over the distinct relevant components of $\mathcal D$,
$$
 \sum_C(1+m_C)
    \left(h_2(\Theta_{2a} C)+\deg(\Theta_{2a} C)\log p\right)
                    \ll d^2\log p.                              \tag{14}
$$
Use the affine chart where both $s_O$ coordinates are nonzero. No $C$ in this sum is contained in the complement because it contains a point with both coordinates nontorsion. Differentiate $G$ exactly $m_C$ times in one of the invariant directions on the factors, chosen transverse to $C$ at its generic point. For $m_C=0$ use $G$ itself. The restriction to $C$ is nonzero generically and vanishes at every point of $C$ lying also on a different component of $\mathcal D'$ in the chart. Indeed $C$ is locally principal on the smooth surface, and after writing $G=f^{m_C}g$ for a local equation $f$, the restriction is $m_C!(\partial f)^{m_C}g$ up to a unit. The two invariant directions span the tangent space, so one is transverse generically.

The differentiated section has degree $O(1+m_C)$ and coefficient height $O((1+m_C)\log p)$ by (9), since $m_C\ll d^2$. Apply (12) on $\Theta_{2a} C$, then (14). The summed projective point heights are $O(d^2\log p)$, and the total number of points is $O(d^2)$ by the same degree count. The lower bound in (5) yields (13). This use of derivatives handles common components without assuming the two equations meet properly everywhere.

## 5. Coarse equations and a local detector away from the exceptional set

We now switch to ordinary abscissa coordinates, where an $O(d)$ height cost is harmless. There is a nonzero polynomial $F_0\in\mathbf Q[x_1,x_2]$ of bidegrees $O(d)$ with $h_1(F_0)\ll d$ whose zero set, away from $a$-torsion in either coordinate, pulls back to the support of $\mathcal D$.

To verify this directly, write $x([a]X)=P_a(x)/Q_a(x)$ using homogeneous doubling. The degrees are at most $d$ and the coefficients have logarithmic size $O(d)$, by iterating the degree-four homogeneous doubling coordinates. The function
$$
           F_0=Q_a(x_1)^2 Q_a(x_2)^2 F^*(X)
$$
is rational in $x_1,x_2$ by sign and Galois invariance. To see the asserted bounds, at a place $v$ use (7) for the four factors in the product. For an absolute family of constants $C_v$ with weighted sum $O(\log p)$ this gives
$$
   |F_0(x_1,x_2)|_v
        \le \exp(C_v)\prod_{j=1}^2
                      \max(|P_a(x_j)|_v,|Q_a(x_j)|_v)^2 .
$$
This holds off the initial pole locus and removes all finite poles, with degree at most $2d$ in each variable by growth at infinity. At archimedean places take coefficient bounds on the unit torus by Cauchy's formula, and at finite places take the Gauss norm on the unit polydisk over the algebraic closure. The stated height bound follows, including the logarithm of the number of coefficients.

Factor $F_0$ over $\overline{\mathbf Q}$ and keep each distinct irreducible nonconstant factor $f$ once. Write $d_f$ for its total degree. Then
$$
                       \sum_f (d_f+h_1(f))\ll d.                \tag{15}
$$
Indeed at finite places use multiplicativity of the Gauss norm. At infinity use multiplicativity of the logarithmic Mahler integral in two variables, and the bound of the logarithmic sum norm by that integral plus $O(d_f+\log(2d_f))$, obtained by applying the univariate coefficient bound first in one variable and then in the other. The integral of the product is at most its logarithmic sum norm. This proves (15) first with multiplicities, which may then be dropped by nonnegativity.

We use the following elementary Galois fact. For any odd integer $m$, every unit of $\mathcal O/(m)$ acts on $E[m]$ by a Galois automorphism over $K=\mathbf Q(i)$, up to a common sign. Lift the unit to $\alpha\in\mathcal O$ congruent to $1\bmod(2)$ and factor $(\alpha)$ into primes away from $2m$. At each split prime, Frobenius on the reduced curve is a Gaussian generator of the corresponding prime ideal. Indeed the endomorphism of a generator has degree the rational prime and zero differential, so is Frobenius followed by an automorphism, one of the four Gaussian units. At inert $\ell$, Frobenius over $\mathbf F_{\ell^2}$ is $[-\ell]$ by trace zero and the Frobenius polynomial. By injectivity of good reduction on prime-to-characteristic torsion, the product of the corresponding Frobenius lifts acts on $E[2m]$ by $[\epsilon\alpha]$ with $\epsilon$ a Gaussian unit. The Gaussian action on the reduced curve has the indicated degree by the dual endomorphism formula, since the dual of $[i]$ is $[-i]$. At a split prime the generator with zero differential may be taken to generate that prime because its differential is the image of the generator in the residue field. Since the full $E[2]$ is $K$-rational and $[i]$ interchanges two of its nonzero points, $\epsilon=\pm1$. These arguments also show that for any odd prime-to-level scalar $\ell$ and arbitrary level $m$, the action $\pm\ell$ occurs on $E[m]$, by using $(\ell)$ directly.

Choose $\sigma$ acting by $\pm2$ on $E[p]$. For each factor define $g_f$ by applying $\sigma$ to $f$, substituting the two duplication abscissa maps, and clearing their denominators using the corresponding degrees of $f$. Then
$$
                \deg g_f\ll d_f,\qquad
                h_1(g_f)\le h_1(f)+O(d_f).
$$
On every torsion pair in $\mathcal T$ with both coordinates nonzero on which $f$ vanishes in abscissae, $g_f$ vanishes as well.

Suppose $X$ has independent coordinates over $\mathcal O$ modulo torsion. If $X\notin\mathcal B$, then for every $f$ we have
$$
                    f(x(X)),\ g_f(x(X))\quad
                    \text{not both zero}.                       \tag{16}
$$
Here $x(X)$ denotes the ordered pair of abscissae. Indeed suppose both vanish and take an irreducible curve $C$ above $f=0$ containing $X$. Then $C$ is a component of $\mathcal D$. Independence excludes torsion cosets through $X$, but does allow translates of elliptic subgroups by nontorsion points. An irreducible curve above $\sigma f=0$ containing $[2]X$ is of the form $\epsilon\sigma C$ for some choice of separate signs $\epsilon$ on the two coordinates. Indeed the finite abscissa map is the quotient by these signs, and the translates of any one component cover the entire inverse image by surjectivity onto the base curve. Thus $X$ also lies on a component of $\mathcal D'$.

If this last component equals $C$, then $[2]C=\epsilon\sigma C$. Iterating, $[2^j]C=\epsilon^j\sigma^j C$. The degrees of projections are unchanged, forcing degree $4^j$ for the restriction of $[2^j]$ to $C$. For a noncoset this is impossible, since only translations in its finite stabilizer can give a generic second point in a given fiber, because a translate by any other torsion point meets the curve in at most finitely many points for each fixed $j$. If $C$ is a coset, some positive power of $\sigma$ fixes $C$ since it is defined over a number field. Taking even $j$ divisible by that power gives $[2^j]C=C$, forcing a torsion coset, which cannot contain $X$. Thus the components are distinct, putting $X$ in $\mathcal B$, a contradiction. This proves (16).

For every such $X\notin\mathcal B$, choose the nonvanishing candidate from each pair in (16), multiply them and bihomogenize. Multiply by the two denominator coordinates of the projective lines to include all tuples with a coordinate at infinity. We obtain a polynomial $B_X$, possibly over a number field, nonzero at $x(X)$, vanishing on all the abscissa pairs of $\mathcal T$, with bidegrees and $h_1$ at most $O(d)$ by (15).

We now bound local depths. Suppose a finite family $\mathcal X$ consists of such independent $X\notin\mathcal B$. Suppose that at every place over a chosen place of $F_0'=\mathbf Q(i,\sqrt{D_1},\sqrt{D_2})$ above each prime $q$ under consideration some $X\in\mathcal X$ is congruent in both elliptic coordinates to a pair in $\mathcal T$ to depth at least $e_q$. The choices may depend on the place. Then
$$
           \sum_q e_q\log q \ll d\sum_{X\in\mathcal X}(1+h_A(X)). \tag{17}
$$
To see this take a number field containing the points, coefficients and torsion. At each finite place, normalize the two projective coordinate pairs and the coefficient vector separately to sup norm one. The negative logarithm of the normalized absolute value of the evaluation is nonnegative. At a place with the indicated congruence it is at least $e_q\log q$, because the abscissa map is integral on the good model, with reciprocal coordinates at the pole. Summing with local degree weights, the product formula bounds the total at finite places by the coefficient height, the degrees times the two input heights, and the archimedean monomial-count bound. Use (2) and sum over $X$. The places over a chosen place of $F_0'$ have total weight at least $1/8$. All extensions preserve the lift condition of §1, since they act on the labels by a common unit. This proves (17) with an absolute constant.

## 6. A uniform Gaussian Kummer lemma

Write $F_0'=\mathbf Q(i,\sqrt{D_1},\sqrt{D_2})$, of degree at most eight, containing both coordinates of $P$. Let $\Gamma=E(F_0')/\mathrm{tors}$ and $\Lambda=\mathcal O P_1+\mathcal O P_2$ in $\Gamma$, where $P_1,P_2$ in this section denote the two coordinates of the transformed pair $P$. Set
$$
  \Delta=[\Gamma\cap(\Lambda\otimes_{\mathbf Z}\mathbf Q):\Lambda]
                         \ll (H')^2 .                          \tag{18}
$$
Indeed the saturated lattice in the real canonical metric has rank four, and its nonzero vectors have length bounded below by an absolute positive constant by Northcott on the fixed curve at bounded field degree, using (2). Its covolume is therefore bounded below by packing. The covolume of $\Lambda$ is at most $\widehat h(P_1)\widehat h(P_2)$ by Hadamard and the basis $P_1,[i]P_1,P_2,[i]P_2$.

Let $k\in\mathcal O\setminus\{0\}$ satisfy $\gcd(Nk,6\Delta)=1$. Over $L=F_0'(E[Nk])$ the extension generated by a pair $Z_1,Z_2$ with $[k]Z_j=P_j$ has translation group the entire
$$
                            E[k]\times E[k].                   \tag{19}
$$
The case of a unit is immediate. Recall $E[k]$ is free of rank one over $\mathcal O/(k)$ by complex uniformization. The Galois group over $F_0'$ of the field $L$ is abelian, acting by Gaussian scalars on $E[Nk]$. It contains the squares of all units of $\mathcal O/(Nk)$ because we can take the lifts up to sign in §5 and square them, since $F_0'/\mathbf Q(i)$ has exponent at most two.

Let $J\subseteq E[k]^2$ be the translation subgroup over $L$. It is stable under those scalar squares by conjugation. In particular it is stable under $2i=(1+i)^2$. As $Nk$ is odd this gives stability under $i$, hence $J$ is an $\mathcal O$-submodule. If $J$ is proper, for some Gaussian prime $\pi\mid k$ its image under $[k/\pi]$ in $E[\pi]^2$ is proper. This follows by reduction modulo the maximal ideals of the finite module, or by the prime-power decomposition. There is a row $\lambda$ nonzero modulo $\pi$ annihilating the image. Then
$$
          W=\sum_j[\lambda_j k/\pi]Z_j\in E(L),\qquad
                     [\pi]W=\sum_j[\lambda_j]P_j .
$$
For $G=\mathrm{Gal}(L/F_0')$ the map $c(\gamma)=\gamma W-W$ takes values in $E[\pi]$. A central element $z$ acting by 4 exists by the square action, and commutation gives
$3c(\gamma)=(\gamma-1)c(z)$.
Since $\pi\nmid3$, subtracting $[1/3]c(z)$ in the $\pi$-torsion from $W$ makes it $F_0'$-rational. Hence the combination $\sum_j[\lambda_j]P_j$ belongs to $\pi\Gamma$. Its quotient lies in the saturation of $\Lambda$ and belongs to $\Lambda$ because multiplication by $\pi$ is invertible on the finite quotient of order $\Delta$. This contradicts the choice of $\lambda$ and proves (19).

## 7. Division orbits of Gaussian matrices

Let $U$ be large with $U^2=o(p)$. Consider the matrices
$$
               A_0(a,c)=
                   \begin{pmatrix}a&-s\bar c\\ c&\bar a\end{pmatrix},
               \qquad \delta(a,c)=\det A_0=Na+sNc.
$$
Direct expansion gives
$$
             A_0^\dagger \operatorname{diag}(1,s)\,A_0
                           =\delta(a,c)\operatorname{diag}(1,s).
$$
Thus the norm congruence is preserved by these matrices, and also by simultaneous multiplication by $k^{-1}\bmod p$ for any Gaussian $k$ prime to $p$. Take
$$
 \Re a\in[U,2U],\quad \Im a\in[1,U/4],\qquad
       \Re c,\Im c\in[1,U/(10(1+|s|))].
$$
Require $\Re a,\Im a$ relatively prime and of opposite parity. Then $a,\bar a$ are coprime in $\mathcal O$, so the matrix is primitive. Its determinant is $\asymp_s U^2$, and its complex singular values are $\asymp_s U$.
Here and in §8 the letter $a$ denotes a Gaussian entry. Take $k$ up to associates with
$$
  k\mid\delta(a,c),\qquad Nk\le U,\qquad
                 \gcd(Nk,J)=1,\qquad J=6|s|\Delta .\tag{20}
$$
Define a family $\mathcal X(A_0,k)$ of division points representing the matrix $A_0/k$ applied to $P$. More precisely choose Gaussian unimodular matrices $U_1,U_2$ with
$U_1 A_0 U_2=\operatorname{diag}(1,\det A_0)$, possible by primitivity. Put $P'=U_2^{-1}P$ and take all
$$
         X=U_1^{-1}\left(Y,[\det A_0/k]P'_2\right),
                              \qquad [k]Y=P'_1.
$$
There are $Nk$ distinct such $X$, in one orbit over $L$ by (19) and the unimodular change of the two coordinates. Each satisfies $[k]X=A_0 P$, and its coordinates are independent over $\mathcal O$ modulo torsion. The height is
$$
                   h_A(X)=h_A(A_0P)/(Nk)
                               \asymp U^2 H'/(Nk),              \tag{21}
$$
using the Hermitian norm from the canonical metric, on which multiplication by $i$ is orthogonal. One may also bound the operator norms of $A_0$ and its adjugate by $O_s(U)$ and use $\det A_0\asymp_s U^2$. Different choices give disjoint sets. Equality would force equality of their rational Gaussian matrices by independence modulo torsion. Primitivity forces the scalar ratio to be a unit, and the rectangle for $a$ excludes a change by a nontrivial unit.

Suppose a good $q$ occurs on the left of (4). Since $q\ge p/4>U$, $q\nmid Nk$. At each extension of the chosen place above $q$, the congruence $P\equiv V$ to depth $e_q$ holds for a $V\in\mathcal T$. Apply the Gaussian matrix $U_2^{-1}$ and choose $Y$ above to be close to the unique $k$-division of $(U_2^{-1}V)_1$ in $E[p]$. This is possible to the same depth since the Gaussian multiplication has unit linear coefficient at $q$, so is invertible on the formal kernel. The second coordinate is already close to the indicated multiple. The resulting $X$ is congruent to
$$
                                k^{-1} A_0 V
$$
with inverse taken modulo $p$. This pair lies in $\mathcal T$, by the norm identity for $A_0$ and invariance under simultaneous multiplication by a unit modulo $p$. The choice of $Y$ may vary with the place.

The set $\mathcal B$ is Galois stable. Thus for each family either all its members belong to $\mathcal B$ or all are outside. If one family is outside, (17) and (21) prove
$$
                           \sum_q e_q\log q \ll d U^2H'.         \tag{22}
$$
In fact the total of $1+h_A(X)$ over that family is $O(Nk+U^2H')=O(U^2H')$. It remains to rule out the alternative that every family lies in $\mathcal B$.

## 8. Two logarithms from Gaussian divisors

The number of pairs $(A_0,k)$ above satisfies the uniform lower bound
$$
          \gg U^4(\log U)^2
                  \left(\frac{\varphi(J)}{J}\right)^3.      \tag{23}
$$
For the proof write $k=d_0\alpha$, with $d_0>0$ an ordinary integer and $\alpha$ a primitive Gaussian integer, meaning coprime real and imaginary parts. Up to units this representation is unique. The least positive integer in $(k)$ is
$$
                              c(k)=d_0 N\alpha,
$$
as one sees by multiplying by $\bar\alpha$ and using the coprime coordinates of $\alpha$.
Restrict to $d_0\le U^{1/8}$, $N\alpha\le U^{1/4}$ with $d_0$ and $N\alpha$ coprime to $J$. Then $Nk\le U^{1/2}$ and $h=c(k)\le U^{3/8}$. The divisibility in (20) is the congruence $Na+sNc\equiv0\bmod h$. Define $W(h)=(\varphi(h)/h)^3$. For each $h$ the count of allowed matrices is
$$
                                \gg_s U^4 W(h)/h .
$$
Indeed, modulo $h$ we may choose $a$ to be any unit of $\mathcal O/(h)$, giving at least $\varphi(h)^2$ classes by prime factorization. Fix $\Re a$ odd and $\Im a$ even as well. In each resulting class modulo $2h$, ordinary Möbius inversion gives $\gg U^2/h^2$ choices with coprime coordinates. To see the uniformity, common divisors must be coprime to $2h$, and the main term is the area divided by $4h^2$ times $\prod_{\ell\nmid2h}(1-\ell^{-2})$. Summing the boundary errors over divisors through $2U$ costs $O(U\log(2U)/h+U)$, negligible for $h\le U^{3/8}$.

For each such $a$ the norm $Nc$ is prescribed to a unit modulo $h$. There are at least $\varphi(h)$ classes. At an odd prime the norm fibers over units have size $\ell+1$ or $\ell-1$ as in §3, and each lift to the next prime power has $\ell$ choices by the nonzero gradient. Each resulting class gives $\gg_s U^2/h^2$ choices of $c$ in the box. This proves the matrix count.

The weight $W(h)$ introduces no logarithmic loss. For positive integers $j$, $W$ has value $w_\ell=(1-1/\ell)^3$ at every positive power of $\ell$. Define a nonnegative multiplicative function $\rho$ by $\rho(\ell^v)=(1-w_\ell)^v$. Then $W*\rho=1$ under ordinary divisor convolution, and $\sum_j\rho(j)/j$ converges by the local $1+O(\ell^{-2})$ factors. Consequently
$$
   \sum_{\substack{d_0\le X\\ (d_0,J)=1}}\frac{W(d_0)}{d_0}
                       \gg (\log X)\,\varphi(J)/J .
$$
Indeed the analogous sum without $W$ has that lower bound by reinserting the prime factors of $J$ in the harmonic series, and convolution bounds the unweighted sum by an absolute multiple of the weighted sum.

For Gaussian integers use the smaller weight
$W_K(\alpha)=\prod_{\mathfrak l\mid(\alpha)}w_{\ell}$,
where $\mathfrak l$ lies above the rational $\ell$. Then $W_K(\alpha)\le W(N\alpha)$. The same convolution proof for Gaussian ideals applies because the correcting factors are $1+O(\ell^{-2})$ with at most two per rational prime. Removing the primes above $J$ costs at most $(J/\varphi(J))^2$ by factoring all Gaussian ideals into the part supported above $J$ and the remaining part. The unrestricted harmonic sum is $\gg\log X$ by counting lattice points in disks. Restricting to primitive generators costs at most $\zeta(2)$, since $W_K(d\alpha)\le W_K(\alpha)$ and $N(d\alpha)=d^2N\alpha$. This gives
$$
   \sum_{\substack{N\alpha\le X,\ \alpha\ \mathrm{primitive}\\
                   (N\alpha,J)=1}}
      \frac{W_K(\alpha)}{N\alpha} \gg (\log X)(\varphi(J)/J)^2.
$$
Use $W(d_0N\alpha)\ge W(d_0)W_K(\alpha)$ and sum over $k$, observing that $1/h=1/(d_0N\alpha)$. This proves (23).

Since $J/\varphi(J)\ll J^{1/8}$, by the Euler factors with the finitely many small primes absorbed in the constant, (18) and $H'\gg1$ imply
$$
             H'\left(\frac{\varphi(J)}{J}\right)^3\gg1 .
$$
Each family has total canonical height $\gg U^2 H'$ by (21). The disjoint families therefore have total height $\gg U^6\log^2 U$. Now choose
$$
                        U=C p^{1/4}(\log p)^{-1/6}
$$
with $C$ a sufficiently large constant depending only on $s$. For sufficiently large $p$ this lower bound exceeds the upper bound $O(d\log p)$ of (13), by (10), since $\log U\asymp\log p$. Some family lies outside $\mathcal B$. Applying (22) proves (4).

**Dependence on the height.** In fact for each fixed $0<\eta<1$ the right side in (4) can be replaced by
$$
             \ll_\eta H'p^2
             \left(p^{-1/2}+\frac{1}{((H')^{1-\eta}\log p)^{1/3}}\right).
$$
To see this, use $J/\varphi(J)\ll_\eta J^{\eta/12}$, which makes the total height at least a constant times $U^6\log^2 U\,(H')^{1-\eta/2}$. Take
$$
             U=C_\eta \max\{2,\ p^{1/4}(H')^{-(1-\eta)/6}(\log p)^{-1/6}\}.
$$
This choice has $U^2=o(p)$ uniformly. If $H'\le p$, we have $\log U\gg\log p$. If $H'>p$, the spare factor $(H')^{\eta/2}$ exceeds $\log^2 p$ for large $p$. In either case a sufficiently large $C_\eta$ makes the lower bound exceed the right side of (13). Apply (22).

## 9. A coarse interpolation lemma at a composite level

Let $\mathcal S\subset E[m]^2$ be any Galois-stable finite set of size $V\ge1$, and let $Q\in A(\overline{\mathbf Q})$ have coordinates independent over $\mathcal O$ modulo torsion. There is a bihomogeneous polynomial $W$ in the two abscissae, with primitive rational integer coefficients, vanishing on $\mathcal S$ and nonzero at $x(Q)$, such that
$$
      \max\{\text{two degrees}\}\ll L,\qquad
                  h_1(W)\ll V L,\qquad
                  L=\sqrt V\log^2(2m).                          \tag{24}
$$
The following proof works also if $m$ is even.

Choose an odd prime $\ell\nmid m$ of size $O(\log(2m))$, by the prime number theorem applied to the product of primes up to a sufficiently large multiple of $\log(2m)$. Use §5 for an automorphism acting by $\pm\ell$ on $E[m]$. Interpolate a nonzero polynomial of total degree $O(\sqrt V)$ through the pairs of finite abscissae of $\mathcal S$ by dimension counting. For each distinct irreducible factor $f$ through $x(Q)$, let $g$ be obtained by Galois conjugation and substitution of the multiplication-by-$\ell$ abscissa maps, clearing denominators. Its degree is $O(\ell^2\deg f)$. Every abscissa pair in the set on $f$ lies on $g$, since a nonidentity $m$-torsion point cannot be killed by $\ell$. Moreover $f,g$ are coprime. Otherwise the same argument as for (16) gives $[\ell]C=\epsilon\sigma C$ for the component $C$ above $f$ through $Q$, impossible by iteration and independence.

For clarity, if two coprime plane polynomials $f,g$ have degrees $a_0,b_0>0$, then any one common point can be separated from all the other distinct common points by a polynomial of degree at most $a_0+b_0$, even when their intersection there is not transverse. Homogenize them in three variables. The homogenizations are still coprime, since neither is divisible by the line at infinity. Choose a linear form $l$ missing the finite intersection set. The quotient by $l$ and the two forms vanishes in degrees at least $a_0+b_0-1$, by counting dimensions for two coprime binary forms. In degree $j$ their common multiples are exactly the multiples of their product. Therefore multiplication by $l$ on the quotient by the two forms is surjective from degree $j-1$ to $j$ in that range. Start with a product of lines separating the chosen point and decrease its degree using that surjectivity. Since $l$ is nonzero at every point of the intersection, the separation persists.

For each factor $f$ not through $x(Q)$, use $f$ itself. For the other factors use $g$ when possible, and otherwise apply the separating polynomial just constructed to the common point $x(Q)$. Homogenize the resulting product in the two abscissae and add the two factors for the coordinates at infinity. This gives geometric existence at degree $O(L)$.

For the height statement use all bihomogeneous monomials at this degree and the evaluation matrix on $\mathcal S$. The rational row space has rank at most $V$. Each row has projective height $O(L)$ by (2) at torsion points. The primitive maximal minors therefore have logarithmic size $O(V(L+\log(2V)))=O(VL)$. A rational basis of the kernel is obtained by solving for pivot columns, one free column at a time, and clearing by the pivot minor. Each vector has the same logarithmic coefficient bound. At least one such vector is nonzero at $x(Q)$ by geometric existence. This proves (24).

**Counting at composite level.** For the Galois-stable diagonal congruence of §1 at level $m$,
$$
                                 V\ll m^3\tau(m).
$$
Indeed for each of the $m^2$ choices of $z_2$ the norm $N(z_1)$ is prescribed. At a split odd prime power $\ell^a$ the number of solutions of $uv=r\bmod\ell^a$ is at most $(a+1)\ell^a$, by sorting $u$ according to its truncated valuation. At inert $\ell$, zero has at most $\ell^a$ preimages, and a nonzero norm requires even valuation $2j<a$. Remove $\ell^j$ and count unit norm fibers modulo $\ell^{a-2j}$. Each has size $(\ell+1)\ell^{a-2j-1}$ by lifting with nonzero gradient. Reinstating the omitted digits costs $\ell^{2j}$. At two the zero fiber has size $2^a$ by divisibility by $(1+i)^a$. For a norm of valuation $j<a$, divide out $(1+i)^j$. A prescribed odd norm modulo $2^{a-j}$ has at most $8\cdot 2^{a-j}$ solutions, by choosing the even coordinate freely and using at most four odd square roots. The remaining lift from modulus $(1+i)^{2a-2j}$ to $(1+i)^{2a-j}$ costs $2^j$. This proves the claimed bound by the Chinese remainder theorem.

Apply (24) with $Q=P$ and use (17) with the resulting single equation and its actual height and degrees. We obtain
$$
        \sum_q e_q\log q
            \ll_\eta m^{3/2+\eta} b^2 H + m^{9/2+\eta}          \tag{25}
$$
for each fixed $\eta>0$, by the elementary divisor bound $\tau(m)\ll_\eta m^\eta$.

## 10. Returning to all integer indices

If $n$ has a prime factor $p\ge n^{1/10}$, take $m=p,\ b=n/p$. By (3), (4) and $H'\asymp_M b^2H$, the sum for the transformed diagonal condition is
$$
       \ll H n^2/(\log(2n))^{1/3}.
$$
The points lifting to $(O,O)$ and the increments of (3) contribute only $O(b^2H+\log(2p))$.

If every prime factor is smaller, form a divisor $m$ by multiplying prime factors with multiplicity until first reaching $n^{1/10}$. Thus $n^{1/10}\le m\le n^{1/5}$. Take $b=n/m$ and apply (25), for example with $\eta=1/10$. The first term is at most $H n^{2-1/25}$ and the second is $O(n^{23/25})$. These suffice even after the increments. Bounded indices are absorbed by the elementary height bound. This proves the Hermitian criterion. Applying it to the four rotations and adding (2) proves (1).

In particular (25) gives a power saving for every index with a divisor $n^\delta\le m\le n^{4/9-\delta}$, for fixed $\delta>0$. More generally if the largest prime divisor of $n$ is at most $n^{1-\delta}$, we have a saving of a power of $n$ throughout the Hermitian criterion and (1). When that prime is $p\ge n^{1/10}$, take $b=n/p$. Then $H'\gg b^2\ge n^{2\delta}$, so §8 with $\eta=1/2$ gives the bound $O_\delta(H n^{2-\min(1/25,\delta/3)})$, also valid by the preceding case when $p<n^{1/10}$.

## 11. An independent estimate at split primes

For each good $q\equiv1\bmod4$ dividing $G_n$, choose one prime above $q$ in $F_0'$. The reduction of $E$ has Frobenius $[\pi_q]$ for a Gaussian prime generator of norm $q$ by §5. The annihilator ideal of the reduction of $R_j$ is $I_j=(\alpha_j)$ in $\mathcal O$, with
$$
                      \alpha_j\mid n,\qquad
                      \alpha_j\mid\pi_q-\chi_j .
$$
Changing the place may conjugate the ideals and does not affect their norms. For any $T\ge1$,
$$
 \sum_{\substack{q\mid G_n\ \mathrm{good,\ split}\\
                  \min_j N I_j\le T}} v_q(G_n)\log q
             \ll H T\,\tau(n)^2+\log(2n).                    \tag{26}
$$
Indeed for a fixed choice of coordinate and ideal, $[\alpha_j]R_j$ is nontorsion in $F_0'$ of height $N I_j\,\widehat h(R_j)$. Its positive formal depth increases by $v_q(n/\alpha_j)\le v_q(n)$ on multiplying by $[n/\alpha_j]$. This follows by the logarithm since the extension at $q$ is unramified and the differential of a Gaussian endomorphism is the scalar in the chosen embedding. Hence $v_q(G_n)-v_q(n)$ is at most the initial depth. Sum using the abscissa height, with a field degree factor of at most eight, assigning each prime only once. There are at most $\tau(n)^2$ ideals dividing $(n)$, by split, inert and ramified factorization. This proves (26).

For opposite signs take $\chi_1=1,\chi_2=-1$ after relabeling. Both $n(\pi_q+1)$ and $(\pi_q-1)n$ are divisible by $\alpha_1\alpha_2$, so their difference gives $\alpha_1\alpha_2\mid 2n$. Thus $N I_1 N I_2\le4n^2$. Taking $T=2n$ proves the stated $O_\epsilon(H n^{1+\epsilon})$ estimate. Also $N I_j\le(\sqrt q+1)^2$. Taking $T=n^{2-\delta}$ gives a power saving for $q\le(n^{1-\delta/2}-1)^2$ when $0<\delta<2$.

At a prime index $n=p>2$, if either $I_j\ne(p)$ its norm is at most $p$. Outside this contribution, both reductions are Gaussian generators, $\pi_q\equiv\chi_1=\chi_2\bmod p$ and $q\ge(p-1)^2$. An ordinary cyclic pair satisfies the determinant condition from §1 and is covered. Each fixed nonsingular Hermitian form additionally selects $O(p^3)$ of the $p^4$ possible pairs, by the invertible change of variables for large $p$ and §3. A finite list leaves most bases uncovered. This is a count of candidate pairs and makes no assertion about their frequencies among contributing primes.

For two quartic seeds with distinct kernels, the terms $B_{n,j}h_{n,j}$ in [Note 101, (17)](101-mean-elliptic-gcd.md) divide $d_{4n,j}$. Consequently (1) and (26) hold for the same parts of the gcd of those products at odd $n$, with annihilator ideals taken at level $4n$. The repeated powers on a single orbit in [Note 15](15-integer-abc-and-finite-exceptions.md) remain uncontrolled.

## 12. Verification

[HermitianOrbit.lean](../lean/HermitianOrbit.lean) checks diagonalization and quaternion multiplication over arbitrary commutative rings, sends an ordinary line to the difference of norms, proves the opposite-sign product certificate and the norm bound in the Gaussian integers, and proves the central-scalar cocycle argument of §6. It also checks the finite height comparison for disjoint orbits and the cost of one fiber. The elliptic, height-theoretic, Galois and asymptotic inputs to these steps are written proofs.

[Exact controls](../scripts/hermitian_orbit.py) verify 396 normalized Miller identities, 11,844 derivative identities, 349,914 quaternion identities, 2,688 diagonalizations, 46 prime-level counts and 1,272 composite congruence counts including even moduli. They also check 28 Smith image sizes for the quaternion matrices and the norm bound on 269,177 pairs of reductions with opposite signs over split primes from 5 through 197. These counts refer to finite calculations only.
