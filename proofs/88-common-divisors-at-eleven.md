# Common divisors of two and three rows near an 11-adic algebraic number

Fix an algebraic $\beta\in\mathbf Q_{11}$ of degree at least three. In the application to [Note 25](25-prescribed-linear-powers.md) it is the root reducing to 2 of
$$
      B(t)=t^8+4t^7+4t^6+4t^5-2t^4+4t^3+4t^2+4t+1 .
$$
Here $B(2)=1177$, $B'(2)=3908$ and $B$ is irreducible modulo 5. Take $n=2$ or $3$ **distinct** rational slopes $P_i=(a_i:b_i)$ in primitive integer coordinates, with $H_i=\max(|a_i|,|b_i|)$, $H=\min H_i\to\infty$ and $\max H_i\le H^K$ for a fixed $K$. Write $P$ for the tuple. We use $|11|_{11}=1/11$.

**Theorem 1.** Suppose
$$
        |a_i-\beta b_i|_{11}\le H_i^{-2+o(1)}.                       \tag{1}
$$
Every fixed nonzero multihomogeneous rational polynomial is nonzero at all sufficiently large tuples. For any two nonzero coprime multihomogeneous integer polynomials $F,G$ in the $n$ pairs,
$$
                 \gcd(F(P),G(P))_{\ne11}=H^{o(1)},                 \tag{2}
$$
where the subscript removes the full power of 11. The multidegrees can differ.

In particular, on the branch of Note 25,
$$
               \gcd(a_1^4+b_1^4,a_2^4+b_2^4)=H^{o(1)}.            \tag{3}
$$
There is no factor 11 since $2^4+1\not\equiv0\bmod11$ and $b_i$ are 11-adic units for large inputs. The same holds for any two products of the four marks $a,b,a-b,a+b$ and the quartic, one product per row. Thus if a common divisor is at least $H^\eta$ for a fixed $\eta>0$ along a sequence, the larger logarithmic height divided by the smaller must tend to infinity. In particular two distinct such rows with the same squarefree quartic kernel and polynomially related heights must have kernel $H^{o(1)}$.

**Theorem 2.** On this degree-eight branch let $H_1\le H_2\le H_1^2$ and $0\le\delta<2/5$. Replace (1) by $|a_i-\beta b_i|_{11}\le H_i^{-2+\delta+o(1)}$. Then
$$
            \gcd(a_1^4+b_1^4,a_2^4+b_2^4)
                  \le (H_1H_2)^{4\sqrt\delta+o(1)}.                 \tag{4}
$$
For the common divisor of the two square parts $h_i$ in $a_i^4+b_i^4=D_i h_i^2$, $D_i$ squarefree, halve the exponent. These bounds are ineffective. The argument allows a different large square divisor on each row. It does not show $h_i=H_i^{o(1)}$ individually.

## 1. Excluding a fixed relation

The external Diophantine input is the integer-vector version of [Schlickewei's Subspace Theorem, Bilu, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5). At the real and 11-adic places, use at each place a full set of independent fixed algebraic linear forms. For nonzero integer vectors of maximum norm at most $\exp(O(B_0))$, a product over all forms and places at most $\exp(-c B_0)$ with fixed $c>0$ forces an infinite subsequence in one proper rational subspace. We take $B_0=\log\prod H_i$. On a subsequence $\log H_i/B_0\to u_i>0$ with $\sum u_i=1$.

Work first under (1), inducting on $n$. For a single slope the assertion about relations follows from finiteness of the zero set on the projective line. Suppose there is a relation for $n$ slopes. Pass to an infinite subsequence on which an irreducible multihomogeneous relation $R$ of multidegree $(d_i)$ holds. Each $d_i$ is positive by induction. Every relation holding infinitely often here is divisible by $R$. Otherwise elimination of the last slope by the resultant gives a nonzero relation among the other slopes, contradicting induction. We may dehomogenize on $b_i\ne0$, use primitivity of the irreducible polynomial in the last variable and then homogenize again. These properties persist on any infinite subsequence.

Take the box of forms of multidegree $(L_i)$, $L_i\ge d_i$, with $N=\prod(L_i+1)$ monomials. Quotient it by the multiples of $R$, of dimension $M=\prod(L_i-d_i+1)$. Choose the integer evaluations of a basis of the quotient made of ordinary monomials as the coordinates of a vector. No fixed nontrivial rational dependence on these coordinates can occur infinitely often. At infinity use the coordinate forms. Each costs at most $(L_*+o(1))B_0$ in logarithmic absolute value, with $L_*=\sum u_i L_i$.

At 11 take translated monomials
$$
             \prod_i (a_i-\beta b_i)^{I_i} b_i^{L_i-I_i}
$$
with weight $w(I)=\sum u_i I_i$. Each costs at most $(-2w(I)+o(1))B_0$. An independent basis modulo $R$ gives independent algebraic linear forms on the original vector. Expand $R$ in the translated basis of its own degree and choose the least weight $w$ of a nonzero term, breaking ties lexicographically. If that first monomial has index $J$, the first terms of all translated monomial multiples in the relation space have indices $J+I$ for $0\le I_i\le L_i-d_i$. The order is additive, these pivots are distinct, and the complementary monomials give the required basis.

The mean weight of the whole box is $L_*/2$, and the removed block has mean $w+(L_*-D)/2$, where $D=\sum u_i d_i$. For (1), the upper bound on the product log divided by $B_0$ is therefore $-M(D-2w)+o(1)$. The Subspace Theorem forces
$$
                              2w\ge D.                             \tag{5}
$$

The translated coefficients lie in $\mathbf Q(\beta)$. Thus (5) holds at each conjugate of $\beta$ as an algebraic vanishing condition. At a given point the complementary linear form may be changed to any independent one, since this only adds higher-weight terms. Make one common projective change of variables taking three conjugates to $0,\infty,1$. The conditions at zero and infinity imply that **every** term has weight exactly $D/2$.

Let $f$ be the resulting polynomial in affine variables. In $f(z_1+1,\ldots,z_n+1)$ the terms of top weight are exactly $f$, and every other term has smaller weight. The condition at 1 forces all the latter terms to vanish. Iterating translation by 1 and using polynomial identity gives invariance under all simultaneous translations. Interchanging the homogeneous coordinates in every pair interchanges zero and infinity and fixes 1, giving invariance also under the opposite unipotent subgroup. These two types of elementary matrices generate $\mathrm{SL}_2$. Over the algebraic closure, scalar adjustment of a projective matrix makes its determinant one. Hence the projective zero locus is invariant under the full diagonal projective linear action.

There is just one orbit of ordered tuples of two or three distinct points, since a projective transformation can send any ordered triple to $0,\infty,1$. The zero locus contains such a tuple, so it contains this dense open orbit. This contradicts $R\ne0$.

## 2. A loss of depth on the degree-eight branch

For two slopes satisfying the hypotheses of Theorem 2, the same computation with $2$ replaced by $2-\delta$ bounds the normalized product log by
$$
      (\delta/2)L_*(N-M) - (1-\delta/2)(D-2w)M +o(1).             \tag{6}
$$
In this case $4w\le D$. Indeed, $R(z,z)$ on the diagonal is nonzero, since otherwise the irreducible relation is the diagonal equation, impossible for distinct points. This univariate polynomial of degree at most $d_1+d_2$ vanishes at $\beta$ to order $r\le(d_1+d_2)/8$, allowing $r=0$. Some translated term of total exponent $r$ must contribute to it. Hence $w\le u_2 r\le D/4$ since $u_2\le2u_1$.

Choose $L_i=c d_i$ with $c$ a sufficiently large integer. Then $L_*=cD$ and $M/N\ge(1-1/c)^2$. Dividing (6) by $DN$ gives a limit superior at most
$$
         \delta-\frac{2-\delta}{4}(1-1/c)^2 .
$$
This is negative for $\delta<2/5$ and large $c$. The same contradiction proves absence of fixed relations under the weakened hypothesis.

## 3. Gcd estimates

Let $F,G$ have multidegrees $d,e$. A nonzero constant gives (2) immediately, so assume both nonconstant. In the equal box $L_i=L$, take the subspace $V_k$ of the ideal $(F,G)^k$ in that multidegree. Write $N=(L+1)^n$ and $M=N-\dim V_k$. For $L\ge(k+1)\max_i(d_i+e_i)$, put $N_{j,l}=\prod_i(1+L-jd_i-le_i)$ for the indices used below. Then
$$
  M=\sum_{j+l<k}\big(N_{j,l}-N_{j+1,l}-N_{j,l+1}+N_{j+1,l+1}\big)
     \ll_{F,G} k^2(L+1)^{n-2}.                                     \tag{7}
$$
Here $j,l\ge0$. Indeed the generators $F^jG^{k-j}$ have only the adjacent relations and their multiples. Reducing a relation modulo $F$ shows that its first coefficient is divisible by $F$, by coprimality. Subtract the corresponding adjacent relation and continue after cancelling $F$. The adjacent relations are independent over the polynomial ring, as seen successively from the first coordinate onwards. Taking dimensions gives
$\dim V_k=\sum_{j+l=k}N_{j,l}-\sum_{j+l=k+1,\ j,l\ge1}N_{j,l}$. Telescoping gives (7), in which the second differences lower the total degree by at least two.

Suppose $g=\gcd(F(P),G(P))_{\ne11}$ is at least $\exp(z B_0)$ along a subsequence for some $z>0$. Choose a basis of $V_k$ from products $F^jG^{k-j}$ times monomials. Divide the evaluations by $g^k$. This gives an integer vector whose coordinates remain independent in the sense of §1, since a dependence would give a fixed polynomial relation before division. Its height is $\exp(O_L(B_0))$.

At infinity use the coordinate forms. At 11 order the translated monomials by increasing weight and row-reduce the chosen basis in this order, obtaining independent algebraic linear forms. Since $11\nmid g$, the leading weight bounds the evaluation of each row. The pivot terms come from the full monomial box after losing $M$ terms of weight at most $L$ each. The full weight sum is $NL/2$. Consequently the normalized product log is at most
$$
 \begin{aligned}
 &(N-M)(L-kz)-(2-\delta)(NL/2-ML)+o(1)\\
 &\hspace{12mm}= NL\left(\delta/2+(1-\delta)\frac M N
                 -\left(1-\frac M N\right)\frac{k}{L}z\right)+o(1).
 \end{aligned}                                                       \tag{8}
$$
All degree parameters are fixed before the input heights increase. In Theorem 1 put $\delta=0$, choose $k=\lfloor\theta L\rfloor$ with sufficiently small fixed $\theta>0$, then take $L$ large. By (7), $M/N=O_{F,G}(\theta^2)$, so (8) is strictly negative in the limit. The Subspace Theorem and §1 contradict this, proving (2).

In Theorem 2 take $F=a_1^4+b_1^4$, $G=a_2^4+b_2^4$. The multidegrees are $(4,0)$ and $(0,4)$, so $M=8k(k+1)$ exactly. For $\delta>0$ put $\theta=\sqrt\delta/4$ and $k=\lfloor\theta L\rfloor$. The expression in parentheses in (8) tends as $L$ grows to
$$
         (1-\delta/2)\frac{\sqrt\delta}{4}\big(4\sqrt\delta-z\big).
$$
For $z>4\sqrt\delta$ fix a large $L$ making it negative. This contradicts §2 and proves (4). The zero-deficit case follows from Theorem 1.

## 4. Four slopes and controls

For four slopes a fixed cross-ratio is possible. At the infinitely many balanced lattice levels of [Note 25](25-prescribed-linear-powers.md), choose two independent vectors $v_1,v_2$ in its coset $(r,1)+66\Lambda_e$, in the cone $2b<a<3b$, of lengths $O(11^{e/2})$. The covering-radius construction there works in two disjoint closed subcones in the interior. Put $v_3=v_1+6v_2$, $v_4=v_1+12v_2$. The new vectors remain in the cone, and their errors modulo $11^{e+1}$ are 7 and 13 times the common original error. They retain exact depth $e$ and unit denominators at 11. Primitive reduction preserves this depth. All four heights are comparable since every nonzero vector of $\Lambda_e$ has length $\gg11^{e/2}$ at these levels.

Writing $\Delta_{ij}$ for determinants of primitive columns, we have
$$
           R=2\Delta_{13}\Delta_{24}-\Delta_{14}\Delta_{23}=0.
$$
The forms $F=\prod_i a_i$ and $G=F+R$ are coprime since none of the variables $a_i$ divides $R$. Their evaluated gcd is $|F|$ and has no factor 11. Thus the restriction to at most three slopes matters for the general claim about arbitrary pairs of forms.

[EndpointQuarticWeights.lean](../lean/EndpointQuarticWeights.lean) checks the numerical relation estimate, the quartic dimension sum and the exponent comparison in (8). The Subspace Theorem, the relation-space argument and the ideal calculation are written proofs.

[Exact arithmetic replay](../scripts/endpoint_quartic_gcd.py) checks irreducibility modulo 5 and enumerates all 60 primitive rows of Note 25 through depth 32 in its cone and height window. The largest quartic gcd among their 1,770 pairs is 13,586. It also constructs a four-row control and checks the ideal dimension by 66 independent rank computations modulo 101. These finite checks give no asymptotic cutoff.
