# A 29-adic zero criterion and the first cyclotomic mirror

Take the member $b=3$ of the family $169\cdot29^{2b}+1=DY^2$. Put $p=29$, $q=80420113$, $D=2q$, $f=4D$, $K=\mathbf Q(\sqrt D)$ and $L=K(\zeta_{29})$. The torsion subgroup of the maximal abelian pro-29 Galois group of $K$ unramified outside 29 is cyclic of order $29^2$. The minus part of the 29-primary ideal class group of $L$ is cyclic of order $29$. Thus the first cyclotomic layer loses a digit even for the fixed coefficient 13. The benchmark asks about the separate progression $b=227+256j$. This calculation concerns the larger family. [Fundamental-unit theorem](12-supported-pell-units.md) · [Benchmark](18-first-square-hit.md)

## The local units

Here $q$ is prime, $13\cdot29^3=317057$, and $317057^2+1=25^2D$. The fundamental unit $\varepsilon=317057+25\sqrt D$ has norm $-1$. The ordinary class number is 1144, coprime to 29. The identity $\varepsilon^2-1=2\cdot317057\varepsilon$ gives valuation three at both primes above 29, which split because $25^2D\equiv1\bmod29$. On principal units the 29-adic logarithm preserves valuation. After dividing the two logarithms of $\varepsilon^2$ by 29, the resulting vector is $29^2 u(1,-1)$ with $u$ a 29-adic unit. The ray-class exact sequence therefore identifies the pro-29 group with $\mathbf Z_{29}\oplus\mathbf Z/29^2\mathbf Z$. The finite ray groups modulo $29^n$ have positive 29-adic invariant exponents $(1,1),(2,2),(3,2),(4,2)$ for $n=2,3,4,5$. The replay certifies the class number and checks all four ray groups. [Gras, §2, equations (2.8)–(2.10)](https://arxiv.org/pdf/1801.04214#page=5) · [PARI and character-sum replay](../scripts/first_mirror_depth.py)

## The first minus class group

Let $\chi=(f/\,\cdot\,)$ be the quadratic character and $\omega$ the Teichmüller character with $\omega(a)\equiv a\bmod29$. The two fields $K$ and $\mathbf Q(\zeta_{29})$ have coprime discriminants. The odd characters of $L$ are precisely $\omega^i,\chi\omega^i$ for $i=1,3,\ldots,27$. For the 14 quadratic twists, the residues of the generalized Bernoulli numbers $B_{1,\chi\omega^i}$ modulo $29^3$, in this order, are

$$
13172,\ 8223,\ 18479,\ 23002,\ 13884,\ 11446,\ 3910,\
21015,\ 11264,\ 1151,\ 6190,\ 22595,\ 17459,\ 19546 .
$$

Only the last is a multiple of 29, and $19546=29\cdot674$ has valuation one. For the pure characters, directly summing $29 B_{1,\omega^i}=\sum_{a=1}^{28}a\omega(a)^i$ gives valuations zero for $B_{1,\omega^i}$ when $i<27$, and minus one for $i=27$. The relative class-number formula is $h^-(L)=Q_L w_L\prod_{\psi\ {\rm odd}}(-B_{1,\psi}/2)$, with $Q_L\in\{1,2\}$. The root-of-unity factor $w_L$ has valuation one because $L$ contains $\zeta_{29}$ and $[L:\mathbf Q]=56$ is prime to 29. Hence $v_{29}(h^-(L))=1-1+1=1$. At the odd prime 29, extension and norm identify the plus part of the class group with that of the maximal real subfield, so the minus part has order 29. [Kriz–Li, §3, equation (24)](https://www.math.columbia.edu/~chaoli/Eisenstein.pdf#page=17)

## A criterion for every exponent in the family

Now let $b\ge3$ vary. Set $u=13p^b$, $u^2+1=DY^2$ with $D$ squarefree, $f=4D$, and $h=h(\mathbf Q(\sqrt D))$. The unit $\varepsilon=u+Y\sqrt D$ is fundamental and $p$ splits into two primes. Write $L_p(s,\chi)=F_\chi((1+p)^s-1)$ for the Kubota–Leopoldt branch, with $F_\chi\in\mathbf Z_p[[T]]$. Its values at zero and one satisfy

$$
F_\chi(0)=-B_{1,\chi\omega^{-1}},\qquad
F_\chi(p)=(1-1/p)\,h\,\log_p(\varepsilon)/\sqrt D,\qquad
v_p(F_\chi(p))=b-1+v_p(h).
$$

The Euler factor at zero is one because $\chi\omega^{-1}$ is ramified at $p$. At one the split class-number formula gives the displayed factor. Conjugation changes both signs in $\log_p(\varepsilon)/\sqrt D$. [Knospe, equations (1.1)–(1.2) and Proposition 2.1](https://arxiv.org/pdf/2401.06100#page=2) · [Leopoldt's formula, Theorem 3.1](https://web.math.ucsb.edu/~castella/BCDDPR.pdf#page=5)

Since $p^2\mid F_\chi(p)$, integrality first gives $p\mid F_\chi(0)$ and then $F'_\chi(0)\equiv-F_\chi(0)/p\bmod p$. This gives two cases.

1. If $v_p(B_{1,\chi\omega^{-1}})=1$, the linear coefficient is a unit. Weierstrass preparation gives one simple zero $T_*\in p\mathbf Z_p$ and a unit factor. There is a unique $s_*\in\mathbf Z_p$ with $(1+p)^{s_*}-1=T_*$. For all $s\in\mathbf Z_p$, lifting the exponent gives $v_p(L_p(s,\chi))=1+v_p(s-s_*)$. In particular

   $$v_p(1-s_*)=b-2+v_p(h).$$

   At an exceptional benchmark exponent, $D^2\le170^2p^b$ therefore forces $|1-s_*|_p\le 16\cdot170^2 p^2/f^2$.

2. If $p^2\mid B_{1,\chi\omega^{-1}}$, the constant and linear coefficients of $F_\chi$ both vanish modulo $p$. Also $p^2\mid h^-(K(\zeta_p))$ for $K=\mathbf Q(\sqrt D)$. Indeed all mixed odd Bernoulli factors are integral at $p$ because their tame quadratic character is nontrivial. The pure cyclotomic factors and the roots of unity have combined valuation zero at the fixed prime 29, as checked above. [Integrality of the mixed factors, Kriz–Li, Lemma 3.1](https://www.math.columbia.edu/~chaoli/Eisenstein.pdf#page=17)

For $b=3$ the first case applies. Modulo $29^3$, interpolation gives $F_\chi(0)\equiv-19546$ and the split class-number formula gives $F_\chi(29)\equiv7569=9\cdot29^2$. The linear coefficient is $7\bmod29$. At $s=1+29z$ we have $30^s-1\equiv29+29^2z\bmod29^3$, so $L_{29}(s,\chi)/29^2\equiv9+7z\bmod29$. The unique zero satisfies **$s_*\equiv204\bmod841$**. Both choices of the square root in the class-number formula give the same residue in the replay. On the benchmark progression the two cases still require a uniform estimate on the distance to one or on the higher mirror divisibility.

The Lean companion proves the finite interpolation identity for every polynomial modulo $29^3$. Substituting the two special values gives the unique next digit $7$. An integral power series at either of the two arguments has the same value as its quadratic truncation modulo $29^3$. The class-number and Iwasawa inputs above are written proofs. [Lean companion](../lean/FirstMirrorDigit.lean)

## What survives in the cyclotomic tower

For the same $b=3$ field set $C_n=\mathbf Q(\zeta_{29^{n+1}})$ and $L_n=K C_n$. For every $n\ge0$,

$$
v_{29}\!\left(\frac{h^-(L_n)}{h^-(C_n)}\right)=n+1.
$$

The relative class-number formula cancels the pure cyclotomic characters. The Hasse unit indices are prime to 29 and the two fields have the same 29-power roots of unity, since $[L_n:C_n]=2$. The remaining odd characters are $\chi\omega^i\rho$, with $i$ odd and $\rho$ a character of the cyclic group of order $29^n$ of wild cyclotomic characters. Write $\zeta_\rho=\rho(30)^{-1}$. Interpolation at zero identifies $-B_{1,\chi\omega^i\rho}$ with $F_{\chi\omega^{i+1}}(\zeta_\rho-1)$. Their Euler factors are one since every character retains nontrivial tame ramification at 29. For $i<27$ the computed constant is a unit, so every specialization is a unit.

For $i=27$, write $F_\chi(T)=(T-T_*)U(T)$ with $U$ a unit and $T_*\in29\mathbf Z_{29}$. If $\rho$ has exact order $29^j$ with $j\ge1$, the valuation of $\zeta_\rho-1$ is $1/\varphi(29^j)<1$. Each specialization then has that exact valuation. The $\varphi(29^j)$ such characters together contribute one, and the trivial character contributes one. Summing gives $n+1$. The argument for this single tame character applies to every row in the valuation-one case above, whatever the distance of its zero from $s=1$. The other 13 tame components were checked for this specific $b=3$. The equality determines the order in the relative minus component. [Iwasawa specialization, Knospe, equation (1.2)](https://arxiv.org/pdf/2401.06100#page=2) · [Relative class numbers, equation (24)](https://www.math.columbia.edu/~chaoli/Eisenstein.pdf#page=17)

In fact this component is **cyclic of order $29^{n+1}$**. Let $c$ be complex conjugation and $\sigma$ the nontrivial automorphism of $K$ fixing $C_n$. Denote by $A_n$ the subgroup of the 29-primary ideal class group of $L_n$ on which both act by inversion. Since 2 is invertible on a 29-group, the norm and extension identities for the two involutions identify the order of $A_n$ with the 29-part of the ratio above.

Consider the step $L_{n+1}/L_n$ with group $G=\langle g\rangle$ of order 29. Extension of ideals $j$ is injective on $A_n$. Indeed, if an ideal becomes principal with generator $\alpha$, its kernel class maps to the unit cocycle $g\mapsto g(\alpha)/\alpha$. A coboundary makes $\alpha$ descend after multiplication by a unit, proving injectivity of this kernel into $H^1(G,\mathcal O_{L_{n+1}}^\times)$. The map commutes with $c$ and $\sigma$. For a unit $e$, all conjugates of $e/c(e)$ have complex absolute value one, so this ratio is a root of unity. The 29-primary roots of unity lie in $C_{n+1}$, where $\sigma$ acts trivially. After localization at 29 and applying the two minus projections, the unit module, and hence its cohomology, vanishes. [Mazur–Ullom, §4, sequence (⋄)](https://www.numdam.org/item/10.5802/jtnb.621.pdf#page=12)

Norm from $A_{n+1}$ onto $A_n$ is surjective. A place above 29 is totally ramified in $L_{n+1}/L_n$, so this step is disjoint from the Hilbert class field of $L_n$. Chebotarev in their compositum represents each ideal class of $L_n$ by a prime that splits completely in $L_{n+1}$. Such a prime is an ideal norm. Projection gives surjectivity on the two minus parts.

The base $A_0$ has order 29. If $A_n$ is cyclic and $B=A_{n+1}$, its subgroup $j(A_n)$ has index 29, so $\dim_{\mathbf F_{29}} B/29B\le2$. On this space $g$ is unipotent, and $1+g+\cdots+g^{28}=(g-1)^{28}=0$. This sum is extension composed with norm. Surjectivity and injectivity give $|A_n|=|j(A_n)|\le|29 B|$. Rank two would give $|29 B|=|B|/29^2=|A_n|/29$, a contradiction. This proves cyclicity by induction.

Here $A_n$ is also the entire 29-primary minus class group of $L_n$. Indeed, the ordinary Bernoulli numbers $B_2,B_4,\ldots,B_{26}$ reduce modulo 29 to $5,28,9,28,26,23,6,9,9,13,25,8,27$. Kummer's criterion gives $29\nmid h(C_0)$. There is just one ramified prime in the cyclotomic tower over $C_0$, so $29\nmid h(C_n)$ for every $n$. Thus the component inherited from $C_n$ vanishes. [Kummer's criterion, Corollary 2.3](https://kconrad.math.uconn.edu/math5230f12/weston.pdf#page=105) · [Greenberg, one-prime class-number criterion](https://sites.math.washington.edu/~greenber/book.pdf#page=71)

## The Galois action on these cyclic groups

Let $\gamma$ fix $K$ and act on the 29-power roots of unity by raising them to 30. On $A_n$ it acts by the scalar $30^{s_*}\bmod29^{n+1}$. In particular its action on $A_2$ is multiplication by **$5917=30+7\cdot29^2\bmod29^3$**.

To fix the orientation, use arithmetic automorphisms $\sigma_a(\zeta)=\zeta^a$ and the Stickelberger element $\theta_m=m^{-1}\sum_{(a,m)=1,\ 1\le a\le m}a\,\sigma_a^{-1}$ for $m=f29^{n+1}$. The integral element $(t-\sigma_t)\theta_m$ annihilates the class group of $\mathbf Q(\zeta_m)$ when $(t,m)=1$. Extension of ideals from $L_n$ to that field is injective on its 29-class group because its degree $\varphi(f)/2=2(q-1)$ is prime to 29. Choose $t\equiv1\bmod29$ with $\chi(t)=-1$. On every mixed tame component the multiplier reduces to $2$ modulo the maximal ideal $(29,\gamma-1)$, so it is a unit. Thus the image of $\theta_m$ in each of these 29-adic components is integral and annihilates that component of the class group. [Stickelberger's theorem, Sharifi, Theorem 4.5.6](https://www.math.ucla.edu/~sharifi/notes/iwasawa-ch04.html)

For the mixed tame character $\alpha=\chi\omega$, evaluate the group ring at $\gamma=\rho(30)$ for every character $\rho$ of the finite wild group. The inverse in $\theta_m$ gives the Bernoulli value $B_{1,\chi\omega^{-1}\rho^{-1}}=-F_\chi(\rho(30)-1)$. Both inverses are needed. Using modulus $m$ for a character of lower 29-power conductor adds no Euler factor because all conductors have the same prime support. The power-series evaluation at $\gamma-1$ converges since its reduction modulo 29 is nilpotent in the group ring of a cyclic 29-group. The finite characters separate elements of the rational group algebra. Thus on the $\alpha$ component $\theta_m$ is the image of $-F_\chi(\gamma-1)$. For the other mixed tame components the same calculation at the trivial wild character gives a unit by the tame table. Their class groups therefore vanish. [Interpolation with wild characters, equation (1.2)](https://arxiv.org/pdf/2401.06100#page=2)

Under norm the cyclic groups $A_n$ form a surjective inverse system with limit $\mathbf Z_{29}$. On it $\gamma$ acts by some $r\in1+29\mathbf Z_{29}$. Its annihilator gives $F_\chi(r-1)=0$, so $r-1=T_*$ by uniqueness. For an independent check at level two put $M=8\cdot29^3$ in the interval computation below. At a candidate scalar $1+y$ with $29\mid y$, each inverse wild group element with exponent $e$ contributes $1-ey+e(e+1)y^2/2\bmod29^3$. The interval sum yields $19546+631y+4y^2\bmod29^3$ on these arguments. Its only root among the 841 candidates gives $1+y=5917$. [Finite group-ring computation](../scripts/first_mirror_depth.py)

The abstract norm and extension identities permit arbitrarily close scalars. On the groups $\mathbf Z/29^{n+1}\mathbf Z$, take norm to be reduction, ideal extension to be multiplication by 29, and the action to be multiplication by $r_m=30^{1+29^m}$ for any fixed $m\ge1$. This action has the full order $29^n$ at level $n$. On level $n+1$, $r_m^{29^n}\equiv1\bmod29^{n+1}$, so the trace $\sum_{i=0}^{28}r_m^{i29^n}$ equals $29\bmod29^{n+2}$. Yet $v_{29}(r_m-30)=m+1$. An estimate uniform in a varying field must therefore use more arithmetic than the orders of the groups and these two maps.

## What the Bernoulli norm bounds

Let $\chi$ be a nontrivial primitive even quadratic character of conductor $f$ prime to 29, and $\psi=\chi\omega^{-1}$ of conductor $M=29f$. Then $B=B_{1,\psi}$ is an algebraic integer in $\mathbf Q(\zeta_{28})$. To see this, write a residue modulo $M$ as the least residue of $29u+fv$, with $0\le u<f,\ 0\le v<29$. In the sum for $B$, the contributions of $u/f$ and $v/29$ vanish by orthogonality of the other character. The remaining terms are integer floors times products of character values. The primitive odd-character formula gives $|B_{1,\psi}|=\sqrt M\,|L(1,\bar\psi)|/\pi$. Splitting the series at $M$ and using partial summation on the tail gives $|L(1,\bar\psi)|\ll 1+\log M$. This estimate holds at all twelve embeddings. [Sharifi, Lemma 4.1.18 and Theorem 4.2.14](https://math.ucla.edu/~sharifi/notes/iwasawa-ch04.html)

The prime 29 splits completely in $\mathbf Q(\zeta_{28})$. At each chosen place above it, $29^{v_{29}(B)}$ divides the absolute norm of $B$, so
$$
 v_{29}(B)\le 6\log_{29}(29f)+O(\log\log(29f)).
$$
This bounds the constant term in the Bernoulli calculation. For a distinguished factor $P(T)$ with roots $T_j$, the ultrametric inequality gives a distinct contribution to the value at $T=29$:
$$
 v_{29}(P(29))
 =\sum_j\min(1,v_{29}(T_j))
 +\sum_{v_{29}(T_j)=1}\big(v_{29}(29-T_j)-1\big).
$$
Here $P$ is monic and $P(0)P(29)\ne0$. The first sum is at most $v_{29}(P(0))$. The second can be arbitrarily large with that constant-term valuation fixed. For $P_k(T)=T-29-29^k$, $k\ge2$, the valuations at $0$ and $29$ are respectively $1$ and $k$. This algebraic example identifies the additional zero-distance estimate required for actual character series.

## Reproducing the finite sums

For $\psi=\chi\omega^i$ its conductor is $29f$, and $B_{1,\psi}=(29f)^{-1}\sum_{a=1}^{29f}a\psi(a)$. Write $a=r+kf$ with $1\le r\le f$ and $0\le k<29$. Character orthogonality kills the term proportional to $r$. Set $H_i(s)=\sum_{k=0}^{28} k\omega(s+kf)^i$, with $\omega(0)=0$. Since $\chi(r)=\chi_8(r)(r/q)$, grouping $r=t+jq$ gives

$$
29 B_{1,\psi}=\sum_{t=1}^{q-1}\left(\frac tq\right)
     \sum_{j=0}^{7}\chi_8(t+jq)\,H_i(t+jq).
$$

The inner sum depends only on $t\bmod232$. In each of the 232 classes, count the nonzero quadratic residues as $v^2\bmod q$ for $1\le v\le(q-1)/2$. Doubling that count and subtracting the number of all $t$ in the class gives the Legendre sum. Computing modulo $29^4$ before dividing by 29 gives the displayed residues modulo $29^3$. Direct sums at $q=17,41$ check the same reduction for every odd character. The replay uses Python, NumPy and PARI/GP. [Replay](../scripts/first_mirror_depth.py)

An independent computation writes residues modulo $Mq$ as $Mv+qj$, with $M=232$, $1\le v<q$, $1\le j<M$, and $\eta=\chi_8\omega^i$. In the first Bernoulli sum the linear terms in $v$ and $j$ vanish by orthogonality. Reducing $Mv+qj$ to its least residue contributes once when $Mv+qj>Mq$. The sum of the Legendre symbols over all $v$ vanishes, giving

$$
B_{1,\chi\omega^i}=\left(\frac Mq\right)\eta(q)
\sum_{j=1}^{M-1}\eta(j)\sum_{1\le v<q(1-j/M)}\left(\frac vq\right).
$$

The C replay enumerates $v=5^n\bmod q$, uses $(v/q)=(-1)^n$, and counts signed mass in 232 intervals. It checks that 5 is a primitive root and reproduces all 14 residues directly modulo $29^3$. [Independent C replay](../scripts/first_mirror_arcs.c)

For a direct first wild check take $M=8\cdot29^2$ in the same interval formula and choose $\rho(30)=\zeta_{29}$. Put $\pi=\zeta_{29}-1$. For a unit $j$, the coefficient of $\pi$ in $\rho(j)\bmod\pi^2$ is the residue of $(j^{28}-1)/(28\cdot29)$ modulo 29. The interval sums give $B_{1,\chi\omega^{27}\rho}\equiv7\pi\bmod\pi^2$; the other 13 constant terms are nonzero. This checks the first wild contribution directly from Bernoulli sums. [First wild computation](../scripts/first_mirror_depth.py)

The same finite calculation gives a second proof of the valuations at every wild layer. For $Q$ a power of 29, set $c_{a,Q}=(fQ)^{-1}\sum_{1\le t\le fQ,\ t\equiv a\bmod Q}t\chi(t)$. These coefficients are 29-adically integral since $\sum_{k=0}^{f-1}\chi(a+kQ)=0$ leaves only a denominator dividing $f$. Also $\sum_{b\equiv a\bmod Q}c_{b,29Q}=c_{a,Q}$, where $b$ runs modulo $29Q$. This follows by splitting the longer range into 29 intervals of length $fQ$ and applying the same vanishing sum. For $\pi_j=\zeta_{29^j}-1$, a primitive character normalized by $\rho(30)=\zeta_{29^j}$ reduces modulo $\pi_j^2$ to $1+e(a)\pi_j$ on units, where $e(a)=(a^{28}-1)/(28\cdot29)\bmod29$ depends only on $a\bmod29^2$. The tame factors also depend only on this residue. Compatibility therefore transfers the coefficient $7$ and the 13 nonzero constants to every $j\ge1$. Conjugate primitive characters have the same valuation.
