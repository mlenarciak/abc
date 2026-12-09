# A split prime preserving two benchmark twists

Write $1+z^2=2dY^2$, where $z=13\cdot29^b$, $b>0$, $Y>0$ and $d$ is odd and squarefree. Put $K=\mathbf Q(\sqrt{2d})$ and $r=r_4(K)$. Fix an odd negative witness $m_-$ and an even positive witness of discriminant $8t$ from the first 2-isogeny descents. The positive **twist parameter** is $m_+=2t$. Take the odd prime supports of the two seeds disjoint. At $r>0$ each seed uses $r$ split primes pairing perfectly with the Rédei kernel. At $r=0$ each uses one inert prime. [Negative witnesses](19-benchmark-two-descent.md#two-small-negative-twists-with-trivial-2-primary-sha) · [Even positive witnesses](28-even-benchmark-twists.md)

Consider fresh primes $q\nmid 754d m_-t$ satisfying
$$
q\equiv1\pmod4,\qquad (2d/q)=(q/13)=(q/29)=1. \tag{1}
$$
For each seed separately, **exactly half** these primes preserve ordinary 2-Selmer dimension one. On the other half it becomes three. For the two seeds together the preserving fraction among (1) is at least $(1-2^{-r})/4$ if $r\ge1$, and exactly $1/4$ if $r=0$. It is also exactly $1/4$ whenever $d$ has a prime divisor $5\bmod8$. These are natural densities for fixed seeds. The primes (1) themselves have density $1/16$, so the simultaneous density at $b=1$ is **$1/64$ of all primes**. A preserving prime gives rank zero and trivial $2$-primary Tate–Shafarevich group on each twist it preserves. The corresponding central value is nonzero by Theorem A of Burungale–Tian’s December 2026 preprint. [Theorem A](https://arxiv.org/pdf/2611.11566v2#page=2)

## The descent matrices after adjoining a prime

All matrix entries in this section lie in $\mathbf F_2$, and $[a/p]$ denotes the additive Legendre symbol. Let $p_i$ run over the prime divisors of $d$. The Rédei matrix $R$ has $R_{ij}=[p_j/p_i]$ off the diagonal and $R_{ii}=[(2d/p_i)/p_i]$. Write $U=\ker R$. For the split primes $s_j$ already in a seed put $C_{ij}=[s_j/p_i]$. The map $C^{\mathsf T}:U\to\mathbf F_2^r$ is bijective. The matrix of the model on which the real place forces positivity is
$$
H=\begin{pmatrix} R&C\\ C^{\mathsf T}&J\end{pmatrix}.
$$
This is the displayed curve on the negative seed and the dual curve on the positive seed. The off-diagonal entries of $J$ are $[s_k/s_j]$. Its diagonal at $s_j$ is the character of either root of the local residual quadratic on that model. The two roots have the same unit squareclass. [Local equations](19-benchmark-two-descent.md#the-equations-at-the-primes-of-d-and-m)

For a new prime satisfying (1) set $a_i=[q/p_i]$, $h_j=[q/s_j]$, $g=(a,h)^{\mathsf T}$ in column notation, and let $\delta$ be the new split-row diagonal. Multiplication by $q$ scales both residual roots at each old $s_j$ by $q$. Reciprocity gives the same row and column at the new prime because $q\equiv1\bmod4$. Thus the enlarged matrix and its Schur complement are
$$
H_q=\begin{pmatrix}M&g\\ g^{\mathsf T}&\delta\end{pmatrix},\qquad
M=\begin{pmatrix}R&C\\ C^{\mathsf T}&J+\operatorname{diag}(h)\end{pmatrix},
\qquad \sigma=\delta+g^{\mathsf T}M^{-1}g. \tag{2}
$$
The kernel pairing makes $M$ invertible for every $h$. Eliminating $M$ leaves the one-by-one matrix $(\sigma)$, so $H_q$ has nullity $1-\sigma$ when the bit is read as an integer. In particular a change to the old diagonal matters even when the new diagonal is zero. [Lean proofs of bordered invertibility and the one-column Schur criterion](../lean/SelmerDepth.lean)

To identify the two isogeny Selmers exactly, let $S$ now include $q$ and put $e_j=[-1/s_j]$ over this enlarged list. Quotient by the rational torsion image $[2d]$ to obtain odd representatives. At 13 and 29 both unit classes occur on the displayed curve by nonsplit reduction and the lifted simple root. They occur on the dual as well, since the unit subgroup is its own annihilator for the odd local Hilbert pairing. At every inert twist prime the image is again the unit subgroup. Away from the bad primes the ordinary unramified condition allows both units. Thus the remaining exponents $(x,y)$ occur at $p_i$ and $S$. Since the $p_i$ are $1\bmod4$ and the $s_j$ split in $K$, adding the $p_i$ equations gives $(2/c)=1$ on every candidate $c$, independently of its sign. Indeed $R\mathbf1=([2/p_i])$ and the column sums for each $s_j$ are $[2/s_j]$. [Local tests and the dyadic row sum](19-benchmark-two-descent.md#one-casselstate-pairing-value-for-a-positive-twist) · [Dyadic interchange for the even seed](28-even-benchmark-twists.md)

On the model requiring positivity at infinity, the dyadic odd image consists of $\pm1\bmod8$, so the row sum supplies the full dyadic test. On the other model the dyadic odd image consists of squares. Its candidate sign is uniquely $(-1)^{e^{\mathsf T}y}$, making $c\equiv1\bmod4$. The same row sum then gives $c\equiv1\bmod8$. On passing to this model the split-root diagonals change by $e$ and the eliminated sign contributes $ee^{\mathsf T}$ in the bottom block. For distinct $s_j,s_k$, reciprocity gives $[s_k/s_j]+[s_j/s_k]=e_je_k$. The normalized matrix on this model is therefore **$H_q^{\mathsf T}$**. The two isogeny Selmers both have dimension $1+\operatorname{nullity}(H_q)$ after restoring $[2d]$.

Write this common dimension as $j\in\{1,2\}$. The target of the ordinary 2-Selmer map carries Fisher's alternating pairing, with radical the image of that map. The rational torsion class $[2d]$ lies in its radical, and the quotient by this class has dimension $j-1\le1$. Hence the pairing vanishes and the map is onto. Its kernel has dimension $j-1$ by the isogeny exact sequence, since both curves have a unique rational point of order two. Thus the ordinary dimension is $2j-1$, equal to one for $\sigma=1$ and three for $\sigma=0$, on both isogenous curves. In the dimension-three case the Mordell–Weil rank and $\operatorname{Sha}[2]$ need further information to distinguish them. [Fisher, Theorem 2.1 and Lemma 2.2](https://arxiv.org/pdf/1509.03234#page=4)

## The cyclic quartic character

For the displayed curve with seed parameter $m$, one root of the residual quadratic at $q$ is the reduction, at a place of $K$ over $q$, of
$$
\lambda_m=dm(\sqrt{2d}-2Yd).
$$
Indeed the quadratic has linear coefficient $4Yd^2m$ and constant $2d^3z^2m^2$. Its norm satisfies
$$
\lambda_m\bar\lambda_m=2d^3z^2m^2=\eta^2,\qquad
\eta=dzm\sqrt{2d},\qquad \bar\eta=-\eta.
$$
This rational norm is nonsquare, so $\lambda_m$ is nonsquare in $K$. Conjugation of $K$ lifts to $K(\sqrt{\lambda_m})$ by sending $\sqrt{\lambda_m}$ to $\eta/\sqrt{\lambda_m}$. Its square negates $\sqrt{\lambda_m}$. The extension of $\mathbf Q$ is cyclic of order four. A primitive quartic Dirichlet character $\psi_m$ for this field has square $\chi_{2d}$. At a split $q$ its value is $(-1)^\delta$ on either model because the dual generator differs by $-1$ and $q\equiv1\bmod4$. This also explains why the sign is independent of the chosen place over $q$. [Kronecker–Weber and Dirichlet characters](https://math.mit.edu/classes/18.785/2021fa/LectureNotes20.pdf#page=1)

Both quartic characters and all the rational characters used here have conductor dividing $M=16\cdot377d\,|m_-|t$. The quadratic extension over $K$ is unramified at odd primes outside $2d z m$ by the norm identity. An order-four Dirichlet character has conductor exponent at most one at odd primes and at most four at 2, by the unit groups modulo prime powers. The intersection of the cyclic quartic field with the multiquadratic field of all our rational symbols is exactly $K$. Thus, even after fixing all these rational symbols compatibly with (1), the bit $\delta$ has its two values with equal prime density. Formula (2) now gives the single-seed fraction. For the two seeds, the quotient of their quadratics' roots is $m_+/m_-$. Hence their two bits differ on split primes by the quadratic character of this rational number.

## Simultaneous preservation

In the coset (1), $a$ and the two old-prime vectors $h_-,h_+$ are independent uniform binary vectors. The odd primes involved have distinct supports, and the fixed splitting character $\chi_{2d}$ has an independent 2-component. The condition $q\equiv1\bmod4$ fixes the sign character and leaves the character of 2 determined by $(2/q)=(d/q)$. All these distribution statements follow from equidistribution in the reduced residue classes of the fixed modulus $M$.

For one seed, solve $M(v,y)^{\mathsf T}=g$. The top rows force $y$ to depend only on $a$, by restriction to $U$. In fact $y$ is uniform when $a$ is uniform, since the restriction map $a\mapsto a|_U$ is onto. The Schur correction is
$$
g^{\mathsf T}M^{-1}g=v^{\mathsf T}Rv+y^{\mathsf T}Jy+h^{\mathsf T}y.
$$
With $a$ fixed, changing $h$ can only change $v$ by an element of $U$, leaving $v^{\mathsf T}Rv$ unchanged. For $r>0$, the character of $m_+/m_-$ has bit $\mathbf1^{\mathsf T}a+\mathbf1^{\mathsf T}h_-+\mathbf1^{\mathsf T}h_+$. Thus the coefficient of $h_-$ in $\sigma_-+\sigma_+$ is $\mathbf1+y_-$, and that of $h_+$ is $\mathbf1+y_+$. Unless $y_-=\mathbf1$, half the choices of $h_-$ make the two bits agree. The independent quartic bit then makes both equal one half the time. This gives the lower bound $(1-2^{-r})/4$. For $r=0$ the two disjoint inert seed primes appear in the rational quotient $m_+/m_-$ and in neither correction matrix. Either one's free character balances the alignment, giving simultaneous fraction $1/4$.

The same balancing works with $h_+$ if $y_-=\mathbf1$ and $y_+\ne\mathbf1$. If both equal $\mathbf1$, the possible $a$ form one coset of $\operatorname{im}R$, when this case occurs at all. On that coset $R(v_- - v_+)=(C_--C_+)\mathbf1$ is fixed, and so is the difference of the two quadratic terms $v^{\mathsf T}Rv$, by symmetry in characteristic two. The only remaining variation in the alignment bit is $\mathbf1^{\mathsf T}a$. This is balanced on the coset when $R\mathbf1\ne0$, precisely when some $p_i\equiv5\bmod8$. This proves the claimed exact fraction in that case.

There is also a short-prime bound for every $r$. Impose $a|_U=0$, using at most $r$ quadratic characters, so both $y$ vanish. Choose $w$ with $Rw=\operatorname{diag}(R)$, which exists because $u^{\mathsf T}Ru=0$ for $u\in U$. Both corrections then equal $w^{\mathsf T}a$. Impose $\chi_{m_+/m_-}(q)=1$ to align the diagonals and require $\psi_{m_-}(q)\, (\prod_i p_i^{w_i}/q)=-1$. These conditions and (1) define a nonempty coset of index $O(2^r)$ modulo $M$. Indeed the rational conditions all admit the identity, and over that rational fiber the quartic character takes both signs. The least-prime-in-a-coset bound under Dirichlet GRH gives a simultaneous preserving prime $q\ll4^r\log^2(2M)$ with an absolute constant. For the small seeds of the witness constructions $\log(2M)\ll\log(2d)$. [Lamzouri–Li–Soundararajan, Theorem 1.4](https://arxiv.org/pdf/1309.3595#page=3) · [Verification of Dirichlet GRH](https://math.mit.edu/~drew/shortgrh/)

## Two split primes in the same coset

Take distinct primes $q,\ell$ from the simultaneous preserving coset just constructed. For $a,b\in\operatorname{im}R$ define
$$
B_R(a,b)=v^{\mathsf T}Rw,\qquad Rv=a,\quad Rw=b .
$$
Changing either preimage by an element of $U$ leaves the value unchanged. This symmetric pairing is nondegenerate on $\operatorname{im}R$: if $v^{\mathsf T}Rw=0$ for every $w$, then $Rv=0$. **Both twice-twisted seeds retain ordinary 2-Selmer dimension one exactly when $B_R(a_q,a_\ell)=0$.** This test depends only on the two vectors of symbols at primes dividing $d$.

Indeed, at the old split primes the diagonal shift is now $\operatorname{diag}(h_q+h_\ell)$. Write $M$ for this shifted old matrix. For $i=q,\ell$ the equation $M(v_i,y_i)^{\mathsf T}=g_i$ forces $y_i=0$ since $a_i|_U=0$. Thus $Rv_i=a_i$, $C^{\mathsf T}v_i=h_i$, and $g_q^{\mathsf T}M^{-1}g_\ell=B_R(a_q,a_\ell)$ in either order and on either seed. The diagonal corrections are the same as for the individual primes. Put $e=[q/\ell]=[\ell/q]$. Each new diagonal gains $e$ from scaling its residual roots by the other prime, and the off-diagonal entries before elimination both equal $e$. Since each individual Schur bit is one, the final two-by-two Schur complement and its determinant over $\mathbf F_2$ are
$$
\begin{pmatrix}1+e & e+B_R(a_q,a_\ell)\\ e+B_R(a_q,a_\ell)&1+e\end{pmatrix},
\qquad 1+B_R(a_q,a_\ell).
$$
When the determinant vanishes, the normalized isogeny nullity is one for $e=0$ and two for $e=1$. Both full isogeny Selmers then have the same dimension $j\ge2$. The ordinary group has dimension at least $j$: its kernel in the isogeny exact sequence has dimension $j-1$ and its image contains rational torsion. This proves both directions of the test without assigning a universal ordinary dimension in the nullity-two case.

Write $k=\operatorname{rank}R$. Among ordered pairs of distinct primes in this coset, the relative fraction preserving both seeds tends to
$$
\frac{1+2^{-k}}{2}.
$$
Here $d$ and the seeds are fixed, and each prime ranges over a dyadic interval whose lower endpoint tends to infinity. To see the uniformity of $a$ on $\operatorname{im}R$, first fix any such $a$. The extra quadratic equality $\chi_{m_+/m_-}=1$ is balanced by a free character at an old prime of one seed, using disjointness. At $r=0$ either old inert prime serves. The final quartic condition selects half of the remaining classes for every $a$. The prime number theorem in arithmetic progressions therefore makes the two vectors independently uniform in the limit; omitting coincident primes has negligible effect. If $a_q=0$, every second vector passes. For each of the $2^k-1$ nonzero first vectors, nondegeneracy gives precisely $2^{k-1}$ passing second vectors (and at $k=0$ every pair passes). No distribution estimate for the mutual symbol is needed.

Two distinct passing primes can also be chosen with $q,\ell\ll4^r\log^2(2M)$. After choosing $q$, impose $B_R(a_q,a_\ell)=0$, one additional rational quadratic character, and exclude $q$ by adjoining it to the modulus. The zero vector $a_\ell$ is compatible with every imposed rational condition, and the quartic sign is still free. The coset index grows by at most two and $\log(2Mq)\ll\log(2M)$ from the first bound and $r\le\omega(d)$.

## Exact controls

At $b=1$, $d=5\cdot61\cdot233$. PARI gives the following ordinary 2-Selmer dimensions, with the same values on the respective dual curves. In the $q=257$ row both old diagonals change, both new diagonals are zero, and both Schur corrections are one. The two last primes have identical quadratic bits at $5,61,233,47,103,13,29$ and are both $1\bmod8$.

| New split prime $q$ | Twist of the $-47$ seed | Twist of the $+824$ discriminant seed |
|---:|---:|---:|
| 53 | 3 | 3 |
| 673 | 3 | 1 |
| 181 | 1 | 3 |
| 257 | 1 | 1 |
| 2089 | 3 | 3 |
| 2609 | 1 | 1 |

Under (1) the three $p_i$ bits, the two old-prime bits and one quartic bit give 64 equiprobable states. The script constructs the matrices and checks that 16 states give each of the four dimension pairs. It also checks each table entry independently with ordinary 2-cover descent. [PARI sign enumeration and elliptic-curve checks](../scripts/benchmark_redei.gp)

For the two-prime test fix $q=373$ with $a_q=(1,1,1)$. Each prime below belongs individually to the same preserving coset and has a nonzero column. Each listed ordinary dimension was computed on both models of both seeds. Here $\operatorname{rank}R=2$, and direct enumeration gives 10 passing ordered pairs out of 16 pairs of image vectors.

| Second prime $\ell$ | $a_\ell$ | $B_R(a_q,a_\ell)$ | $[q/\ell]$ | Ordinary dimension |
|---:|:---:|---:|---:|---:|
| 1637 | $(1,1,1)$ | 0 | 1 | 1 |
| 14797 | $(1,1,1)$ | 0 | 0 | 1 |
| 3389 | $(0,0,1)$ | 1 | 1 | 3 |
| 8713 | $(1,1,0)$ | 1 | 0 | 3 |

## A two-prime moment at a fixed coefficient index

Let $\mathcal C$ be the preserving coset above, of index $J\ll2^r$ modulo $M$, and put $V=\operatorname{im}R$, $h=|V|=2^k$. For odd $n$ write $\chi_n(p)=(p/n)$, including its zero values at $p\mid n$. For $\xi\in V^*$ let $\epsilon_\xi(p)=(-1)^{\xi(a_p)}$ on $\mathcal C$. It extends to a product of the quadratic characters at $p_i\mid d$. Call $n$ nonresonant if no $\chi_n\epsilon_\xi$ is constant on the reduced classes in $\mathcal C$ lifted to modulus $\operatorname{lcm}(M,n)$. In particular this holds if the squarefree kernel of $n$ contains a prime outside $M$.

For primes $q\in(X,2X]$ in $\mathcal C$ form $S_X(\xi)=\sum_q(\log q)\chi_n(q)\epsilon_\xi(q)$. The coset indicator is an average of $J$ Dirichlet characters with unit phases. For nonresonant $n$ every resulting character is nonprincipal and has conductor dividing $\operatorname{lcm}(M,n)$. The prime-sum estimate under Dirichlet GRH gives $|S_X(\xi)|\ll\sqrt X\log^2(2MnX)$ uniformly in $\xi$ and $J$. Primes deleted by imprimitive characters contribute at most $\log(Mn)$. [Montgomery–Vaughan, Chapter 13, conditional estimates](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/17.0_pp_419_451_Conditional_estimates.pdf#page=7)

Write $B^*$ for the form on $V^*$ transported from $B_R$ by its induced isomorphism $V\simeq V^*$. Character orthogonality gives a separated expansion

$$(-1)^{B_R(a,b)}=h^{-1}\sum_{\xi,\eta\in V^*}(-1)^{B^*(\xi,\eta)}(-1)^{\xi(a)+\eta(b)}.$$

The sign matrix has pairwise orthogonal rows of squared norm $h$, so its operator norm is $\sqrt h$. The preserving indicator is $(1+(-1)^{B_R(a,b)})/2$. Multiplying by $\chi_n(q)\chi_n(\ell)\log q\log\ell$ and summing over $q\asymp X$, $\ell\asymp Y$ in the two dyadic intervals therefore gives, at every nonresonant index,

$$\ll \sqrt{hXY}\,\log^4(2MnXY).$$

Indeed the bilinear term is bounded by $h^{-1}\sqrt h\,\|S_X\|_2\|S_Y\|_2$, with $\|S_X\|_2\le\sqrt h\max_\xi |S_X(\xi)|$. Removing $q=\ell$ costs $O(\min(X,Y)\log^2(2XY))$, which this estimate covers. There is no mutual Legendre symbol in the prime sums. Alternatively, taking $a_q\in W$, $a_\ell\in W^\perp$ for a fixed subspace gives a rectangular preserving family of relative density $1/h$ inside $\mathcal C^2$. The full preserving family has relative density $(1+1/h)/2$.

For a fixed Dirichlet polynomial with coefficients $|c_n|\le d_4(n)/\sqrt n$ through $Z$, its total nonresonant contribution is consequently

$$\ll\sqrt{hXYZ}\,\log^7(2MXYZ).$$

Here $d_4$ is the fourfold divisor function and $\sum_{n\le Z}d_4(n)/\sqrt n\ll\sqrt Z\log^3(2Z)$. This coefficient bound covers both a single normalized elliptic Dirichlet series and the convolution of two such series by the Hasse bound at good primes. The logarithmically weighted pair-count main term for fixed data is $(1+1/h)XY/(2J^2)$. The displayed error is smaller than that scale if $Z\log^{14}(2MXYZ)=o(XY/(hJ^4))$. Resonant indices require their own main-term analysis.

For comparison put $N=96512d^2$, $N_-=Nm_-^2$, $N_+=Nt^2$ and $Q=8t|m_-|$. For either seed the conductor after the common twist is $N_i(q\ell)^2$. Its balanced approximate functional equation therefore has nominal length $Z_i\asymp\sqrt{N_i}XY$. For the product the conductor is $N_-N_+(q\ell)^4$ and the nominal length is $Z_{\mathrm{prod}}\asymp\sqrt{N_-N_+}(XY)^2$. Substituting these lengths in the **fixed-polynomial bound**, relative to the pair-count scale and up to logarithms, gives respectively

$$J^2\sqrt h\,N_i^{1/4},\qquad J^2\sqrt h\,(N_-N_+)^{1/4}\sqrt{XY}=J^2\sqrt h\,\sqrt{NQ/8}\,\sqrt{XY}.$$

These are sizes of upper estimates. Neither implies a lower bound for the actual error or the moment. The two character discriminants now have product $Q(q\ell)^2$ in absolute value, so the exceptional central-product target includes $\sqrt Q\,XY\,N^{-3/4}$ up to subpower factors. The separated prime sums give cancellation for short polynomials. A central-value lower bound still requires control at the longer conductor-determined lengths. [Seed conductors and conditional central-product comparison](28-even-benchmark-twists.md#what-this-gives-for-the-benchmark)


For $Q=N^{s+o(1)}$ and separate multipliers $u_\pm=d^{\delta_\pm+o(1)}$, the exceptional exponent is $-3/4+s/2+(\delta_++\delta_-)/4$ under the same BSD and group-order inputs. A lower exponent $-\gamma$ beats this upper exponent precisely when $2s+\delta_++\delta_-+4\gamma<3$. Thus a common multiplier $d^{\delta+o(1)}$ and a lower bound $N^{-o(1)}$ have room for a power saving when $s+\delta<3/2$. [Lean logarithmic transfer and strict threshold](../lean/RamifiedTwist.lean) · [Conditional upper bound](28-even-benchmark-twists.md#what-this-gives-for-the-benchmark)

## A lower bound on half of the candidate pairs would suffice

Let both primes range in the same interval $(X,2X]$ inside $\mathcal C$. Give each distinct ordered pair equal weight, and put $h=2^{\operatorname{rank}R}$. Write $G(T)$ for the fraction of all these pairs with
$$|L(E_{m_-q\ell},1)L(E_{m_+q\ell},1)|\ge T.$$
This definition uses every candidate pair before testing $B_R=0$. If $F$ is the actual fraction passing that test, inclusion–exclusion gives a fraction at least $G(T)+F-1$ that both pass and attain $T$.

With the small seeds and $X=d^{\delta/2}$ for fixed $\delta>0$, the uniform two-prime estimate gives $F=(1+1/h)/2+o(1/h)$. Indeed the relative error for two primes is $O(Jh\log(2X)\log^2(2M(2X)^2)/\sqrt X)$ and $Jh^2=d^{o(1)}$. Thus showing $G(T)\ge1/2-o(1/h)$ would already give at least $(1/2-o(1))/h$ of all candidate pairs with both witnesses minimal and their central-value product at least $T$. At $b=1$ the limiting passing fraction is $5/8$, so every limiting lower bound on $G(T)$ strictly greater than $3/8$ suffices there. [Uniform counting error](32-many-split-prime-twists.md#prime-ranges-and-the-quadratic-large-sieve)

For $Q=N^{s+o(1)}$ an admissible target is $T=N^{-\gamma}$ with $0\le\gamma<3/4-(s+\delta)/2$ on the subfamily in question. Such a joint lower-tail estimate, obtained without the pairing indicator in the analytic average, would contradict the conditional exceptional upper bound. Proving it and bounding the odd primary groups remain open.
