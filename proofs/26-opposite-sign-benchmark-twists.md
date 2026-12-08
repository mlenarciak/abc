# Opposite-sign twists of analytic rank zero on the benchmark

Put $z=13\cdot29^b$ and $1+z^2=2dY^2$, with $b>0$, $d$ odd squarefree and $Y>0$. Let $E_m$ be the twist by $m$ of the benchmark curve $B^{(d)}$. Write $r=r_4(\mathbf Q(\sqrt{2d}))$ for the narrow class-group 4-rank and $k=\max(1,r)$. There are coprime odd fundamental discriminants $m_-<0<m_+$, both prime to $754d$, with

$$
 \operatorname{rank} E_{m_\pm}(\mathbf Q)=0,\qquad
 \Sha(E_{m_\pm})[2^\infty]=0,\qquad L(E_{m_\pm},1)\ne0.
$$

Each discriminant has $k$ prime factors. Every prime of $|m_-|$ and all but at most one prime of $m_+$ are $O(\log^2(2d))$. For absolute constants $C,A$ one has $|m_-|\le(C\log^2(2d))^k$ and $m_+\ll(2d)^A$. If $r=0$, both discriminants have prime absolute value $O(\log^2(2d))$. More generally the positive side has the same bound as the negative side whenever the functional at 13 or 29 specified below vanishes. This includes every even $b$.

The analytic implication uses Theorem A of Burungale–Tian's preprint, revised December 5, 2026. By Gross–Zagier–Kolyvagin, both full Tate–Shafarevich groups are finite of odd order. The benchmark height comparison still requires a lower bound for the central values independent of the shrinking period and an upper bound for those odd orders. [Negative twists and the positive isogeny descent](19-benchmark-two-descent.md) · [Burungale–Tian, Theorem A](https://arxiv.org/pdf/2611.11566v2#page=2) · [Benchmark height threshold](09-quartic-twist-and-bennett-skinner-frey.md)

## The positive pairing as a product of local symbols

Let $p_1,\ldots,p_n$ be the primes of $d$, all $1\pmod4$. Take all auxiliary primes $q_j\equiv1\pmod4$, split in $\mathbf Q(\sqrt{2d})$, so that their columns $C_{ij}=[p_i/q_j]$ pair perfectly with $U=\ker R$, as in the two-descent. When $r=0$, use one inert auxiliary prime $q\equiv1\pmod4$ and let $C$ have zero columns. Let $m>0$ be the product of the chosen primes. Impose $(Ym/p_0)=+1$ and $(Ym/p_1')=-1$, where $\{p_0,p_1'\}=\{13,29\}$. Here $[a/p]$ denotes the additive Legendre symbol.

The larger isogeny Selmer group modulo the rational class $[2d]$ has dimension two. Its sign generator is exactly $-1$: the class passes every odd row since all the primes in those rows are $1\pmod4$. For the other generator take the positive class

$$c=p_0\prod_i p_i^{x_i}\prod_j q_j^{y_j},\qquad R x+C y=t,\qquad t_i=[p_0/p_i].$$

The other block rows uniquely complete this solution. The inert prime, when used, is absent from $c$. The first descent gives $(2/c)=+1$ and $c\equiv1\pmod4$, hence $c\equiv1\pmod8$. For each split $q$ choose $i_q^2=-1$ in $\mathbf F_q$ with $1+zi_q\ne0$. In multiplicative notation the pairing is

$$
 \langle-1,c\rangle
 = -\prod_{j:y_j=1}\left(\frac{2(1+z i_{q_j})}{q_j}\right). \tag{1}
$$

Here $-1$ as a pairing *value* denotes the nonzero element of the two-element target. It gives ordinary 2-Selmer dimension one. When both choices of $i_q$ give units their Legendre symbols agree because $(1+zi_q)(1-zi_q)=2dY^2$ and $q$ splits; if $q\mid Y$, take the unit choice. [The two dimensions and Fisher's radical criterion](19-benchmark-two-descent.md#one-casselstate-pairing-value-for-a-positive-twist)

To prove (1), put $A=4Yd^2m$, $B=2d^3z^2m^2$. The covering for $-1$ is $t'^2=-u^4+A u^2v^2-B v^4$. Its conic in $(S,V,T)=(u^2,v^2,t')$ has equation $S^2-ASV+BV^2+T^2=0$. At the rational point $(2+z^2,Y/(dm),z)$ its tangent is $S-AV+zT=0$. Thus the function for evaluating the pairing is $\lambda_+/u^2$, with $\lambda_\pm=u^2\pm zt'-Av^2$. In detail, parametrize the conic by three binary quadratics $(f,g,h)$. The tangent pulls back to a rational constant times a linear form squared. Since $S/V=u^2/v^2$, the ratio of the tangent to $S$ represents the same squareclass as Fisher's function $f$ divided by a parameter squared, up to a rational constant. Multiplication by this constant preserves the product of the local Hilbert symbols by reciprocity. [Fisher, equation (8), the parametrization (9), and the function on the first covering, pp. 10–13](https://arxiv.org/pdf/1509.03234#page=10)

The local Hilbert factors at 2 and infinity are one since $c$ is a square there. At each odd bad prime use $u=1,v=0,t'=i$, choosing a local square root of $-1$ for which $1+zi$ is a unit. Such a choice exists because the two possible residues sum to 2. At a prime of $d$ choose $zi\equiv1$, giving unit 2. At 13 and 29 the unit is $1\pmod p$. At an auxiliary $q$ its residue gives $1+zi_q$. A unit paired with a unit gives Hilbert symbol one at an odd prime; when $p\mid c$, the factor is the Legendre symbol of the unit.

At any other odd $p$, choose a primitive local solution with $uv\lambda_+\lambda_-\ne0$. Local solubility and smoothness allow the finitely many excluded points to be avoided. Direct expansion gives

$$\lambda_+\lambda_-=2d\,\bigl(Yu^2-dm(2+z^2)v^2\bigr)^2.$$

If $p$ divided both factors, then $t'\equiv0$ and $u^2\equiv Av^2$. The cover would then give $Bv^4\equiv0$, contradicting primitivity since $p\nmid2dzm$. Thus $v_p(\lambda_+/u^2)$ is even and its Hilbert symbol with the unit $c$ is one. This includes the good primes dividing $Y$. Altogether the pairing is $\prod_i(2/p_i)^{x_i}\prod_j((1+zi_{q_j})/q_j)^{y_j}$. Substituting $(2/c)=1$ and $(2/p_0)=-1$ gives (1). [Lean tangent identity](../lean/SelmerDepth.lean) · [Exact PARI/GP checks](../scripts/benchmark_redei.gp)

## Choosing the last prime

Restrict $t$ to a functional on $U$ by the dot product. If $t|_U=0$, the equation $Rx+Cy=t$ and the perfect pairing give $y=0$. Formula (1) is then $-1$ for every list meeting the first-descent conditions. These primes can all be chosen at $O(\log^2(2d))$ by bounded-index quadratic character tests. At $r=0$ the lone inert prime costs the same. Furthermore $z^2\equiv-1\pmod{p_i}$ gives $(z/p_i)=(2/p_i)$ for every prime of $d$. Consequently the two columns at 13 and 29 satisfy $t_{13}+(b\bmod2)t_{29}=R\mathbf1$. At even $b$, $t_{13}$ always vanishes on $U$. [Prime bounds, Theorems 1.1 and 1.4](https://arxiv.org/pdf/1309.3595#page=2) · [Independent verification of Dirichlet GRH](https://math.mit.edu/~drew/shortgrh/)

Suppose $t|_U\ne0$. Choose $u_0\in U$ with $t(u_0)=1$. For a vector $u\in U$ put $P_u=\prod p_i^{u_i}$. A split prime $q$ defines the functional $v_q(u)=[P_u/q]$. Choose the first $r-1$ functionals to be a basis of the annihilator of $u_0$ in $U^*$. At each step impose $v_q(u_0)=0$ and $v_q(u)=1$ for a vector $u$ annihilated by all preceding columns and independent of $u_0$. These requirements are compatible with $(2d/q)=+1$ and $q\equiv1\pmod4$ by independence of the corresponding rational squareclasses. The index is bounded at each step and preceding primes cannot recur. Each $q$ therefore costs $O(\log^2(2d))$.

Write $b_j=[2(1+zi_{q_j})/q_j]$. Choose $w\in U$ so that $v_{q_j}(w)=b_j$ for $j<r$, possible by independence. Require $v_{q_r}(u_0)=1$ to complete the basis. Restricting $Rx+Cy=t$ to $U$ then gives $y_r=1$ and

$$ \sum_j b_j y_j=t(w)+v_{q_r}(w)+b_r\pmod2.$$

It suffices to choose the last prime with $b_r=t(w)+v_{q_r}(w)$ and the two prescribed signs at 13 and 29. This uses one extra splitting condition over the Gaussian integers.

Indeed let

$$F=\mathbf Q(i,\sqrt{1+iz},\sqrt{1-iz}),\qquad K_0=\mathbf Q(i,\sqrt{2d}).$$

In $\mathbf Q(i)$ the two radicands have valuation one at $1+i$, and their product has the nonsquare class $2d$. They thus give independent squareclasses. Complex conjugation exchanges them, so $\operatorname{Gal}(F/\mathbf Q)$ is dihedral of order eight, with maximal abelian subfield $K_0$. At a prime splitting in $K_0$ the two possibilities for its Frobenius in $F$ are central and give opposite signs on $\sqrt{1+iz}$. This realizes either Gaussian symbol in (1). The field is unchanged on removing a Gaussian square from either radicand. The odd common Gaussian divisors of $1+iz$ and $1-iz$ are absent since their sum is 2. Unique factorization and $1+z^2=2dY^2$ therefore give $1+iz=\alpha s^2$ in $\mathbf Z[i]$ with $N(\alpha)=2d$. At a prime dividing $Y$, choose the embedding for which the original radicand is a unit. Removing the Gaussian square preserves its residue symbol there.

In fact the absolute discriminant is exactly $2^{22}d^4$. Write $k_0=\mathbf Q(i)$. At every prime dividing $2\alpha$, $X^2-\alpha$ is Eisenstein since $\alpha$ is squarefree and $v_{1+i}(\alpha)=1$. Elsewhere the polynomial discriminant is a unit. The relative discriminant of $k_0(\sqrt\alpha)/k_0$ is therefore $(4\alpha)$ of norm $2^5d$, and likewise for $\bar\alpha$. The third quadratic extension of $k_0$ inside $F$ is $K_0$. Its absolute discriminant is the product of those of the three rational quadratic subfields, with absolute value $4(8d)^2$. Dividing by $|D_{k_0}|^2$ gives relative discriminant norm $2^4d^2$. The conductor–discriminant formula for the biquadratic extension $F/k_0$ now gives $|D_F|=4^4(2^5d)^2(2^4d^2)=2^{22}d^4$. PARI verifies the degree and this equality directly at $b=1,3$, including $Y=25$. [Eisenstein integral basis, Sutherland, Theorem 11.5](https://math.mit.edu/classes/18.785/2021fa/LectureNotes11.pdf#page=2) · [Conductor–discriminant formula, Milne, Theorem 3.27](https://webusers.imj-prg.fr/~christophe.cornut/M2/Ref/Milne_CFT.pdf#page=169)

For the last prime absorb the rational character at $P_w$ into the radicand. Put $\beta=2P_w(1+iz)$ and $F_w=\mathbf Q(i,\sqrt\beta,\sqrt{\bar\beta})$. Its central sign at a prime splitting in $K_0$ is $(-1)^{b_r+v_{q_r}(w)}$, so prescribe it to be $(-1)^{t(w)}$. The same dihedral and discriminant arguments apply: multiplying by a prime $p\mid P_w$ exchanges the two possible Gaussian prime factors above $p$ modulo squares, and $2$ is a unit times $(1+i)^2$. Thus the Gaussian squarefree core still has norm $2d$ and $|D_{F_w}|=2^{22}d^4$.

Adjoin $\sqrt{P_{u_0}},\sqrt{13},\sqrt{29}$ to $F_w$ to get $L$. These three rational squareclasses are independent. Their multiquadratic field intersects $F_w$ trivially: the maximal abelian subfield of $F_w$ has squareclasses generated by $-1,2d$, while these three positive odd squareclasses have independent, disjoint supports. Hence $[L:\mathbf Q]=64$. In addition to the selected central sign in $F_w$, require $(P_{u_0}/q_r)=-1$ and the two signs at 13 and 29 needed for the product $Ym$. The result is a **single central element** of $\operatorname{Gal}(L/\mathbf Q)$. Its primes therefore have natural density $1/64$ for each fixed $d$ and fixed first $r-1$ choices. They split in $K_0$, and $v_{q_r}(u_0)=1$ excludes every preceding prime.

There is also an explicit size bound for this prime. Over $k_0=\mathbf Q(i)$ the extension $L/k_0$ is multiquadratic. Each nontrivial character corresponds to a squarefree Gaussian radicand with odd support dividing the ideal $(377d)$ and valuation at most one at $1+i$. Its norm is at most $2(377d)^2$. The quadratic conductor divides the ideal generated by four times that radicand, giving maximum conductor norm $Q\le32(377d)^2$. Since the desired Frobenius fixes $i$, apply Thorner–Zaman's Theorem 1.1 with the abelian subgroup $\operatorname{Gal}(L/k_0)$. Here $[k_0:\mathbf Q]=2$ and $|D_{k_0}|=4$, so their bound is $q_r\ll Q^{521}+Q^{367}\ll d^{1042}$. Multiplying by the preceding primes gives $m_+\ll_\epsilon d^{1044+\epsilon}$ for every $\epsilon>0$, since $(C\log^2(2d))^r\le d^{2+o(1)}$. This explicit, unoptimized exponent concerns witness size. Finally construct $m_-$ by the negative-twist proof, excluding the primes of $m_+$ in its modulus. The modulus still has logarithm $O(\log(2d))$, so the negative bound persists and the discriminants are coprime. [Thorner–Zaman, Theorem 1.1 and (1.6)](https://arxiv.org/pdf/1604.01750#page=2)

For the $b=1$ control the positive generator at $p_0=29$ is $c=29\cdot61q$ for $q=401,1009$. Formula (1) reads $-((1+377i_q)/q)$ because $q\equiv1\pmod8$. Its values are $-1,+1$. It also gives $+1$ at $401+17(16\cdot377d)^4$. Ordinary 2-cover descent confirms the corresponding dimensions $1,3,3$. Thus the Gaussian symbol distinguishes the two outcomes even when all residue classes modulo the given fourth power agree. [Three controls with the same local matrices](19-benchmark-two-descent.md#one-casselstate-pairing-value-for-a-positive-twist) · [Computational replay](../scripts/benchmark_redei.gp)

At $b=19$ the narrow 4-rank is three. For $p_0=13$ and $m=73\cdot173\cdot281$, the split-prime exponent vector is $(1,0,1)$, the product (1) is $-1$, and an independent ordinary 2-cover computation gives Selmer dimension one. To reproduce the additional control in PARI/GP, load the benchmark script with a 256 MB stack and evaluate `check_positive_pair(19,[73,173,281],13)`. [Implementation](../scripts/benchmark_redei.gp)

For the height application, $N=96512d^2$. When $r=0$, the product $|m_-m_+|$ is already $N^{o(1)}$. A quantitative lower bound $L(E_{m_-},1)L(E_{m_+},1)\gg_\epsilon N^{-\epsilon}$ on such witnesses, and period-independent upper bounds on their odd-order Tate–Shafarevich groups, remain separate arithmetic questions. In the case $t|_U\ne0$, one can now pose the positive central-value question over the explicit density-$1/64$ class of last primes. Its natural density holds with the kernel and earlier primes fixed and does not give a short-interval moment uniform in $d$.

## An explicit lower bound with the period retained

The two witnesses can each be multiplied by many products of new inert primes. A separate count gives the exact fixed-kernel proportions and a uniform lower bound on the number of twists with ordinary 2-Selmer dimension one. [Counting inert multipliers](27-inert-twist-multipliers.md)

Let $E_0$ be the $X_0(N)$-optimal curve in the rational isogeny class of the base curve $B^{(d)}$, and $V_0$ the Euclidean area of its Néron period lattice. Put $Q=|m_-m_+|$ and $L_\pm=L(E_{m_\pm},1)$. Taking the November 2026 Chi–Liu–Nie preprint, Theorem 1.1, as an external input, we obtain the following without an assumption about the odd part of $\Sha$:
$$ J=\frac{\sqrt Q\,|L_+L_-|}{2V_0}\ \in\ \mathbf Z_{>0}. $$
In particular $|L_+L_-|\ge 2V_0/\sqrt Q$. At narrow 4-rank zero this gives $|L_+L_-|\gg V_0/\log^2(2d)$. [Chi–Liu–Nie, Theorem 1.1](https://arxiv.org/pdf/2610.25672v2#page=2) · [Wiersema–Wuthrich, equation (1) and Theorem 2(b)](https://arxiv.org/pdf/2004.05492#page=2)

Indeed, $|c_0(E_0)|=1$ by that preprint. Both twist characters are primitive, quadratic, nontrivial, and coprime to $N$. Wiersema–Wuthrich therefore give $\sqrt{|m_\pm|}\,|L_\pm|/|\Omega^\pm(E_0)|\in\mathbf Z_{>0}$ using the nonvanishing already proved. Isogenous elliptic curves and their corresponding twists have equal $L$-functions. In their convention $\Omega^+$ integrates over all real components and $\Omega^-$ is the primitive imaginary period. The product $\Omega^+|\Omega^-|=2V_0$: for a rectangular period lattice there are two real components, while for a lattice generated by $u$ and $u/2+iv$ with $u,v>0$ the primitive imaginary period is $2iv$ and there is one component. At conductor 32 the pair $(17,-3)$ gives a normalized product of 4 on the optimal model $X_0(32):y^2=x^3+4x$. Using the period area of its isogenous curve $y^2=x^3-x$ gives 2. Both numerical errors are below $10^{-20}$. [Optimal model of level 32](https://www.lmfdb.org/EllipticCurve/Q/32/a/4) · [Period conventions](https://arxiv.org/pdf/2004.05492#page=2) · [PARI check](../scripts/benchmark_redei.gp)

On the benchmark progression the two curves in the isogeny class have period areas within a factor two. There $V_0\asymp\log(2x)/(d^{3/2}x)$. At a sufficiently large benchmark exception $x\ge(2d/170)^2$, whence $V_0\ll\log(2d)/d^{7/2}\ll N^{-7/4}\log(2N)$. A lower bound $|L_+L_-|\gg_\epsilon N^{-\epsilon}$ on these witnesses would force $J\gg_\epsilon\sqrt Q\,N^{7/4-\epsilon}$ for each $\epsilon>0$, absorbing the logarithm in the exponent loss. The integrality theorem supplies $J\ge1$. It leaves the growth of this positive integer open. [Period asymptotic, isogeny comparison and benchmark threshold](09-quartic-twist-and-bennett-skinner-frey.md#size-and-threshold)

The finite comparison is also formalized. Set $y=(d/85)^2$ and $L=|L_+L_-|$. If $x\ge y$, $\log(2y)\ge1$, and $V_0\le C\log(2x)/(d^{3/2}x)$ with $C\ge0$, then
$$\sqrt Q\,L\,d^2d^{3/2}\ \le\ 2\cdot85^2 C J\log(2y).$$
The proof uses $\log(x/y)\le x/y-1$ to compare $\log(2x)/x$ with $\log(2y)/y$. It makes the constant from the benchmark exception explicit. [Lean scalar transfer](../lean/RamifiedTwist.lean)

Burungale–Tian's Theorem B gives a bound for a 2-adic valuation with constants depending on the base curve. Its admissible twists are positive local squares at the chosen bad places. At $r=0$ the positive witness is inert in $\mathbf Q(\sqrt{2d})$, which excludes its being simultaneously a local square at 2 and at every prime of $d$, by quadratic reciprocity. The negative witness fails positivity. Theorem A, applied to each twist as a curve in its own right, is the analytic input used for their nonvanishing. [Burungale–Tian, §§1.1.2–1.1.3 and (1.6)](https://arxiv.org/html/2611.11566v2#S1.SS1.SSS2)

## A weaker conditional target at 4-rank zero

Assume the rank-zero Birch–Swinnerton-Dyer formula and the bound $|\Sha(E_m)|\ll_\epsilon N(E_m)^{1/2+\epsilon}$ for the two witness curves. On a sufficiently large benchmark exception these assumptions imply
$$ |L_+L_-|\ \ll_\epsilon\ \sqrt Q\,N^{-3/4+\epsilon}. $$
Thus at $r=0$ a lower bound $|L_+L_-|\gg N^{-3/4+\eta}$ for any fixed $\eta>0$ would already exclude sufficiently large exceptions on that subfamily under the two stated assumptions. The group-order bound here concerns the remaining odd part. [Goldfeld–Szpiro, (1.1) and the BSD formula (3.1)](https://www.numdam.org/item/CM_1995__97_1-2_71_0.pdf#page=2)

To verify the exponent, use the displayed benchmark curve $E=B^{(d)}$ with period area $V$ and denote by $C_m$ its twist's finite Tamagawa product. Since each odd fundamental $m$ is coprime to $2N$, the conductor is $Nm^2$. The full real periods of the two opposite twists multiply to $4V/\sqrt Q$. The base curve has positive discriminant. Twisting rescales each period by $1/\sqrt{|m|}$ and interchanges the real and imaginary axes for the negative twist. At old primes the twist is unramified, and at each new prime its integral discriminant has valuation six, so the differential remains minimal. The product satisfies $C_{m_+}C_{m_-}\ll b^2 4^{\omega(d)+\omega(Q)}$: the multiplicative fibers at 13 and 29 have indices $4,4b$, each moving type III* prime has Tamagawa number two, and each new prime has type I$_0^*$ with Tamagawa number at most four. The prime 2 contributes a bounded factor. In the $b=1$ control the twists $-47,+401$ have Tamagawa products $256,512$ and conductor ratios $47^2,401^2$. Their full real periods give the predicted ratio to twenty decimal places. [Witness checks](../scripts/benchmark_redei.gp) · [Base fibers](09-quartic-twist-and-bennett-skinner-frey.md) · [Pal, Theorem 3.2](https://arxiv.org/pdf/1012.0094#page=7) · [Tate algorithm and Tamagawa numbers, Cremona §3.2](https://johncremona.github.io/book/fulltext/chapter3.pdf)

The BSD formula and the assumed group-order estimate now give $|L_+L_-|/\sqrt Q\ll_\epsilon V b^2 N^{1+\epsilon}$ after rescaling $\epsilon$, since $Q$ is polynomial in $N$. Here $V b^2\ll (\log(2x))^3/(d^{3/2}x)$ as $x=29^b$. The function $(\log(2x))^3/x$ is decreasing once $\log(2x)>3$, so the exceptional bound $x\ge(d/85)^2$ gives $V b^2\ll N^{-7/4}(\log(2N))^3$. Substitution proves the assertion. At $r=0$ one has $Q\ll\log^4(2d)$ and can absorb this last size factor in any positive exponent loss.
