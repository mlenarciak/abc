# Counting rank-zero twists after adjoining inert primes

Put $z=13\cdot29^b$ and $1+z^2=2dY^2$, with $b>0$, $d$ squarefree and $Y>0$. Let $E_m$ be the twist by $m$ of the rational curve $B^{(d)}$ of conductor $N=96512d^2$. Fix either witness $m_0$ constructed in the preceding note. It is an odd fundamental discriminant prime to $754d$, with ordinary 2-Selmer dimension one. Consider positive squarefree multipliers $u$ supported on the prime set

$$\mathcal P=\{\ell:\ \ell\nmid754d m_0,\ (2d/\ell)=-1\}.$$

Call $u$ admissible if $u\equiv1\bmod4$, $(u/13)=(u/29)=1$, and $\dim_{\mathbf F_2}\operatorname{Sel}_2(E_{m_0u})=1$. Then $m_0u$ is still fundamental, its twist has conductor $N(m_0u)^2$, and the rational rank is zero with trivial 2-primary Tate–Shafarevich group. Theorem A of Burungale–Tian's December 2026 preprint gives $L(E_{m_0u},1)\ne0$. Gross–Zagier–Kolyvagin gives finiteness of the full Tate–Shafarevich group, hence its order is odd. [Construction of the two witnesses](26-opposite-sign-benchmark-twists.md) · [Local conductor and period calculation](26-opposite-sign-benchmark-twists.md#a-weaker-conditional-target-at-4-rank-zero) · [Burungale–Tian, Theorem A and its introduction](https://arxiv.org/pdf/2611.11566v2#page=2)

For **fixed** $d,m_0$, the fraction of these squarefree multipliers $u\le X$ that are admissible tends to **$1/8$ for a negative witness and $1/16$ for a positive witness**. Both fractions are relative to the squarefree integers supported on $\mathcal P$. Writing $A_{\mathcal P}(X)$ for their total count and $\kappa$ for the appropriate fraction, the admissible count equals $\kappa A_{\mathcal P}(X)+O_{d,m_0}(X/(\log X)^{3/4})$.

There is a separate **uniform** lower bound. Let $M=8\cdot377d|m_0|$. For each $\eta>0$ there is $c_\eta>0$ such that, for $X\gg_\eta (\log(2M))^{2+\eta}$, at least $c_\eta A_{\mathcal P}(X)$ admissible multipliers lie in $(X/2,X]$. This holds for every class-group 4-rank. In particular for fixed $\delta,A>0$, $X=d^\delta$ and $|m_0|\le(2d)^A$, as $d$ grows the number in that interval is

$$\gg_{\delta,A}\frac{X}{\sqrt{\log X\,\log\log(3d)}}.$$

The uniform prime estimate uses only GRH for rational Dirichlet characters. The resulting family gives a concrete set on which to study the *size* of the central values in the height problem. [Verification of the Dirichlet theorem](https://math.mit.edu/~drew/shortgrh/) · [Conditional height comparison for a pair of twists](26-opposite-sign-benchmark-twists.md#a-weaker-conditional-target-at-4-rank-zero)

Allowing a positive fundamental discriminant divisible by 8 gives another family, with a different dyadic condition and fixed-kernel fraction $1/4$. [Even positive twists](28-even-benchmark-twists.md)

## What changes in the descent

Write $p_i$ for the primes of $d$, $q_j$ for the old split primes of $m_0$, and $R,C$ for the Rédei matrix and the matrix of split-prime columns. In the construction $R$ is symmetric and $C^{\mathsf T}$ maps $U=\ker R$ bijectively to the split-prime coordinate space. This includes the case of zero split primes. The local Kummer images on both isogenous curves at a new inert prime are precisely the two unit squareclasses. At an old split $q_j$ multiplication of the twist parameter by $u$ multiplies both residual quadratic roots by $u$. Thus the lower-right matrix block $J$ in each first descent acquires the diagonal $H$ with entries $h_j=[u/q_j]$, using additive Legendre symbols. The rows at the $p_i$ and the real, dyadic and $13,29$ tests from the witness proof still apply. In particular the latter two signs agree with the seed's by hypothesis. For a negative witness the same argument gives dimension one in each isogeny Selmer group for every $J+H$. This proves that the three rational residue tests alone suffice on the negative side. [Local images, split roots and dyadic conditions](19-benchmark-two-descent.md#local-conditions-on-both-isogenous-curves) · [Bordered matrix lemmas in Lean](../lean/SelmerDepth.lean)

Suppose $m_0>0$. Let $p_0$ be the one of $13,29$ at which $(Ym_0/p_0)=+1$. As in the witness proof, $-1$ and the positive class $c_0=p_0\prod p_i^{x_i^0}\prod q_j^{y_j}$ form a basis modulo the rational torsion image. For $E_{m_0u}$ choose the positive class $c$ with the same $p_0$ exponent. Its top equation is $Rx+Cy'=t$ with $t_i=[p_0/p_i]$. Pairing with $U$ gives $y'=y$. Subtracting the old and new bottom equations now gives

$$x=x^0+k,\qquad k=Lh,\qquad L=(C^{\mathsf T}|_U)^{-1}\operatorname{diag}(y),\qquad
 c=c_0P_k\bmod\mathbf Q^{\times2},\qquad P_k=\prod_i p_i^{k_i}.$$

In particular $c$ can change while the split-prime exponents $y$ remain fixed. The seed pairing value is $-1$ in multiplicative notation. Writing $u_3=\prod_{\ell\mid u,\ \ell\equiv3\bmod4}\ell$, the value after twisting is

$$\boxed{\displaystyle \langle-1,c\rangle_{m_0u}
 =\langle-1,c_0\rangle_{m_0}\left(\frac{c}{u_3}\right).}$$

Thus the ordinary 2-Selmer dimension is one if $(c/u_3)=+1$ and three if $(c/u_3)=-1$. A dimension-three result leaves the split between rank and Tate–Shafarevich group undetermined. If all the added primes are $1\bmod4$, the pairing is preserved for every $h$. [Basis, tangent and seed pairing](26-opposite-sign-benchmark-twists.md#the-positive-pairing-as-a-product-of-local-symbols) · [Fisher, Theorem 2.1 and Lemma 2.2](https://arxiv.org/pdf/1509.03234#page=4)

To check the formula, set $m=m_0u$, $A=4Yd^2m$, $B=2d^3z^2m^2$. On the covering $t'^2=-s^4+As^2v^2-Bv^4$ the tangent function is $(s^2+zt'-Av^2)/s^2$. At the old places its Hilbert symbols have the same product as before. Indeed the factors at the split $q_j$ depend only on $y$, and $(2/c)=1$ determines the product $\prod_i(2/p_i)^{x_i}$ since $p_0,y$ are fixed. The other old places, including 2, contribute one. The good-prime argument from the preceding note applies off the enlarged support.

At a new $\ell\equiv1\bmod4$ take $(s,v,t')=(1,0,i_\ell)$ with $i_\ell^2=-1$ and $1+zi_\ell$ a unit. One choice works since the two residues sum to 2. The class $c$ is a unit at $\ell$, so the local symbol is one, including when $\ell\mid Y$. At a new $\ell\equiv3\bmod4$, one has $\ell\nmid Y$ since $z^2=-1\bmod\ell$ is impossible. Write $A=\ell a$, $B=\ell^2 b_1$ with $a,b_1$ units. The residue $-b_1$ is a square because $(-2d/\ell)=+1$. Take $s=\ell$, $v=1$, $t'=\ell\tau$. Hensel's lemma gives both roots of $\tau^2=-b_1+\ell a-\ell^2$. The two residues $\pm z\tau-a$ have nonzero sum $-2a$, so choose one giving a unit. The tangent numerator then has valuation one and its denominator has valuation two. Its Hilbert symbol with $c$ is exactly $(c/\ell)$. Multiplication over the new primes proves the formula.

## The fixed-kernel count

Let $F(\sigma)=\prod_{\ell\in\mathcal P}(1+\ell^{-\sigma})$ for $\sigma>1$ and put
$$ C_{\mathcal P}=\frac1{\sqrt\pi}\lim_{\sigma\downarrow1}(\sigma-1)^{1/2}F(\sigma)>0. $$
The logarithm of the product is $\tfrac12\log\zeta(\sigma)-\tfrac12\log L(\sigma,\chi_{2d})$ plus a function continuous at 1, by the absolutely convergent prime-power corrections and finitely many exclusions. The Selberg–Delange estimate gives $A_{\mathcal P}(X)\sim C_{\mathcal P}X/\sqrt{\log X}$. The same estimate applies to squarefree multiplicative weights obtained by multiplying each allowed prime by a sign depending on its residue modulo $M$. For fixed $M$, the prime number theorem in arithmetic progressions gives their required prime-average estimate with any fixed logarithmic saving. The weights on prime powers of exponent at least two vanish. [De la Bretèche–Tenenbaum, Theorem 1.2 and equation (1.10)](https://tenenb.perso.math.cnrs.fr/PPP/On-SD.pdf#page=3)

For a positive witness let $Z(\ell)$ be the vector of additive rational character values at $13,29$, all $p_i$ and all old split $q_j$. On each of the two sets of inert primes $\ell\equiv1,3\bmod4$ every vector occurs with equal prime density. The odd squareclasses in $Z$ have distinct prime supports. Adjoining $-1$ and $2d$ keeps them independent by sign and the valuation at 2. These facts give the stated densities by quadratic reciprocity and the prime number theorem in progressions.

Record a prime of the first set by $(0,Z(\ell),0)$ and one of the second by $(1,0,Z(\ell))$, and add these vectors over $\ell\mid u$. Their images generate the full product vector space. The three resulting coordinates are the parity $a$ of the number of $3\bmod4$ factors and two vectors $Z_1,Z_3$. A Fourier character on this finite group restricts on each prime set to a constant sign or a balanced linear character of $Z$. Each set has prime density $1/4$. Thus every nontrivial Fourier mode has signed prime mean at most $1/4$ and absolute counting contribution $O_{d,m_0}(X/(\log X)^{3/4})$ by the same theorem. This gives equidistribution of the aggregate sign vectors to that error for each fixed seed.

The constraints $a=0$ and zero total bits at $13,29$ select one eighth of the aggregate vectors. Among them toggle the $p_0$ bit in both $Z_1$ and $Z_3$. All total bits, hence $k$, stay fixed. The symbol $(c/u_3)$ changes sign because $c$ contains $p_0$ exactly once. This fixed-point-free pairing selects exactly half of that eighth. For a negative witness the three original bits alone are equidistributed and suffice.

## The bound as the kernel varies

Write $T_{\mathcal P}(X)=\prod_{\ell\le X,\ \ell\in\mathcal P}(1+1/\ell)$. Fix $\eta>0$ and choose $0<\tau<1/2$ with $(1-\tau)/2>1/(2+\eta)$. Put $w=X^{\tau/20}$. Give the squarefree products $v$ of primes in $\mathcal P$ below or equal to $w$ weight $1/v$. Their total weight is $T_{\mathcal P}(w)$. For a positive witness impose just $v\equiv1\bmod4$ and $(c_0/v_3)=1$, where $v_3$ is the product of its $3\bmod4$ primes. Fourier projection onto these two zero bits retains at least a quarter of the total weight, because every signed Euler product $\prod(1\pm1/\ell)$ in the projection is positive. For a negative witness impose only the first bit. The expected $\log v$ before imposing either condition is at most $\sum_{p\le w}\log(p)/p=\log w+O(1)$. Discarding $v>X^\tau$ therefore costs at most $(1/20+o(1))T_{\mathcal P}(w)$.

For each retained $v$ append a prime $q$ in $(X/(2v),X/v]$ that is $1\bmod4$, is inert, and corrects the two total signs at 13 and 29. Now $(vq)_3=v_3$. On the positive side let $J_i=[p_i/v_3]$ and $\lambda=L^{\mathsf T}J$. Since $(c_0/v_3)=1$, the final pairing requirement is just

$$ \lambda\cdot h(q)=\lambda\cdot h(v), \qquad h_j(n)=[n/q_j]. $$

If $\lambda=0$ the equality is automatic. Otherwise it prescribes one character represented by a nonempty product of old split primes. Its support makes it independent of the four characters at $-1,2d,13,29$. Thus the prime $q$ lies in a coset of index 16 or 32, uniformly in the 4-rank. Every character involved has modulus dividing $M$. By Dirichlet GRH, a coset of index $I$ in this calculation has prime count on $(T/2,T]$ equal to $(\operatorname{li}(T)-\operatorname{li}(T/2))/I+O(\sqrt T\log(2MT))$. The normalized character expansion has coefficient absolute sum one. For $X\gg_\eta(\log(2M))^{2+\eta}$ and $T=X/v\ge X^{1-\tau}$ the error is smaller than half the main term. The strict inequality defining $\tau$ absorbs both logarithms. [Montgomery–Vaughan, Theorem 13.7, equation (13.21)](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/17.0_pp_419_451_Conditional_estimates.pdf#page=7)

The resulting $u=vq$ has a unique factor larger than $\sqrt X$ for sufficiently large $X$. Summing over $v$ therefore counts distinct admissible multipliers and gives $\gg_\eta XT_{\mathcal P}(w)/\log X$. Mertens' estimate over all primes gives $T_{\mathcal P}(w)\gg_\eta T_{\mathcal P}(X)$. Also $A_{\mathcal P}(X)\ll XT_{\mathcal P}(X)/\log X$ by an elementary estimate. In fact, for the squarefree support indicator $f$, expand $\sum_{n\le X}f(n)\log n$ over $p\mid n$ and bound $\sum_{p\le X/m}\log p\ll X/m$. For the complementary $\sum f(n)\log(X/n)$ use $\log(X/n)\le X/n$. Adding the two estimates proves the claimed upper bound and the uniform positive proportion.

For $X=d^\delta$ and polynomially bounded $|m_0|$, put $W=(\log(3M))^8$. Partial summation of (13.21), applied to the principal and quadratic characters, gives
$$\sum_{\substack{W<p\le X\\p\in\mathcal P}}\frac1p
=\tfrac12\log\frac{\log X}{\log W}+O_{\delta,A}(1).$$
The excluded primes above $W$ cost $O(\log(2M)/W)$. Thus $T_{\mathcal P}(X)\gg_{\delta,A}\sqrt{\log X/\log\log(3d)}$, giving the stated absolute lower bound. The fixed-kernel asymptotic and the uniform result concern the count of twists. Estimating an average of $L(E_{m_0u},1)$ on them still requires an analytic weight.

## Arithmetic controls

At $b=1$ the positive witness is $401$ and $c_0=29\cdot61\cdot401$. Multiplying by $19\cdot31$ or $59\cdot71$ passes the same tests at 13 and 29 and keeps the old split diagonal fixed. The two pairing multipliers are $-1,+1$, giving ordinary 2-Selmer dimensions $3,1$. Independent ordinary 2-cover descent agrees in both cases. Multiplying by $37\cdot41$ changes the old diagonal on both isogenous curves while preserving the original pairing. The script also checks both signs of the witness at $b=2$, where the class-group 4-rank is zero, and verifies the conductors and root numbers in these examples. [Exact PARI/GP controls](../scripts/benchmark_redei.gp) · [Arithmetic verification report](../ARITHMETIC.txt)

The multipliers $11\cdot19$ and $31\cdot307$ both change $c_0$ to $c=29\cdot5\cdot401$. The old generator predicts the opposite dimension on each. With $c$ the predictions are respectively three and one, as confirmed by ordinary 2-cover descent. At this seed there are $8192$ aggregate sign states. Exact enumeration finds $1024$ satisfying the three residue conditions, with $512$ giving each dimension. [Generator solve, tangent checks and finite count](../scripts/benchmark_redei.gp)
