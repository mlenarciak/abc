# Ramification of two-twist lifts over the torsion field

For quadratic twists $A,B$ of an elliptic curve over $\mathbf Q$, let $K$ be their ratio field, $\chi$ its quadratic character, $W=\mu_3\otimes\chi$, and $F=\mathbf Q(A[3],B[3])$. A central correction to a lift of two 3-Selmer cocycles takes values in $W$. Write $I_q$ for inertia over $\mathbf Q_q$ and $I_{F_w}$ for inertia over a completion of $F$ above $q$. The following example, using the real quadratic field from Neon's moving-prime calculation, shows that the two local conditions
$$
 \ker\big(H^1(\mathbf Q_q,W)\to H^1(I_q,W)\big)
 \quad\subseteq\quad
 \ker\big(H^1(\mathbf Q_q,W)\to H^1(I_{F_w},W)\big)
$$
can differ even when every Tamagawa number is prime to three.

## A refined cup in the ratio field

For an odd prime power $h=\ell^k$, fix a twisting identification $B[h]\simeq A[h]\otimes\chi$. Assume $\ell\nmid c_q(A)c_q(B)$ for every $q\ne\ell$. Set $X=\operatorname{Spec}\mathcal O_K[1/\ell]$, let $j:\operatorname{Spec}K\to X$ be its generic point, and put $V=A[h]|_{G_K}$ and $V'=B[h]|_{G_K}$. There is a bilinear pairing
$$
 \operatorname{Sel}_h(A/\mathbf Q)\times\operatorname{Sel}_h(B/\mathbf Q)
 \longrightarrow \operatorname{Pic}(X)/h.
$$

Start over $\mathbf Q_q$. At $q\ne\ell$, each local point modulo $h$ has a representative in the identity component since multiplication by $h$ is invertible on the rational component group over $\mathbf Q_q$. In the maximal unramified extension the connected special fiber is $h$-divisible, as is the formal group. Hence the local Kummer class restricts to zero on inertia. This persists after restriction to $K$. The low-degree Leray sequence for $j$ now extends each restricted Selmer class uniquely to $H^1(X,j_*V)$ or $H^1(X,j_*V')$. Indeed the stalk of $R^1 j_*V$ at a geometric closed point is $H^1(I,V)$ for its inertia group. [Schaefer–Stoll, local Kummer conditions, §4](https://ftp.mathe2.uni-bayreuth.de/stoll/papers/p-descent-long.pdf#page=6)

Cup the two extended classes via the twisted Weil pairing $j_*V\otimes j_*V'\to\mu_h$. At every completion of $K$ the twisting isomorphism identifies the two Kummer images, which are self-annihilating under local Tate duality. The generic Brauer class of the cup is therefore zero by Brauer–Hasse–Noether. Since $X$ is regular of dimension one, $\mathrm{Br}(X)\to\mathrm{Br}(K)$ is injective. The Kummer sequence identifies the cup with a unique element of $\operatorname{Pic}(X)/h$. This construction is canonical for the chosen twisting identification. Inverting further primes gives the corresponding cup in the localized class group by functoriality. The distinction between absolute and relative inertia affects the proposed criterion for vanishing. [Kummer sequence](https://stacks.math.columbia.edu/tag/03PK) · [Harari, the Brauer group of a regular integral scheme](https://www.imo.universite-paris-saclay.fr/~david.harari/enseignement/m2brauer22/etalbrauer.pdf#page=50)

## A central class at 5

Take $A:y^2=x(x-1)(x-6)$ and its twist $B=A^{(D)}$ with $D=3085349$. At $2,3,5,D$ the respective Tamagawa lists are $(2,2,2,1)$ and $(2,2,2,4)$, and these primes include all bad primes. At 5 the curves are locally isomorphic with split multiplicative reduction of type $I_2$. Thus $W=\mu_3$ locally. A Tate parameter $t$ has valuation two, and
$$
 F_w=\mathbf Q_5(\mu_3,t^{1/3})=\mathbf Q_5(\mu_3,5^{1/3}).
$$
Indeed, cubing is an automorphism on $\mathbf Z_5^\times$, and $t=5^2u$ for a unit $u$. The Kummer class of 5 has nonzero restriction to $I_5$, since its valuation is one and remains one after unramified base change. Its restriction to $G_{F_w}$ is zero. Consequently two central corrections differing by this class give identical restrictions over $F_w$ and distinct local conditions over $\mathbf Q_5$. [Tate uniformization and the mod-$N$ representation, §9](https://samirsiksek.github.io/siksek.github.io/modcurves2.pdf#page=11)

This distinction survives in the class-group calculation. The certified ordinary class group of $K=\mathbf Q(\sqrt D)$ is $C_3^2$. Both 2 and 3 are inert, and the ramified prime over $D$ has class of order dividing two. The primes $P,\bar P$ over 5 have coordinates $(1,0),(2,0)$ in one PARI basis. A Kummer correction over $K$ descending with the sign $\chi$ has opposite valuations modulo three at these primes. Specifying $(1,-1)$ therefore contributes $[P]-[\bar P]=2[P]\ne0$ in $\mathrm{Cl}(K)/3$. If the correction is unramified elsewhere outside $2,3,D$, all other valuations away from these primes are multiples of three. The class relation rules out a global correction with those prescriptions. Allowing 5 in the class-group quotient reduces the group to $C_3$.

In particular, prescribing unramified central corrections over $\mathbf Q_q$ gives a stronger lifting problem than prescribing unramifiedness over $F_w$. An equivalence with the latter requires taking the kernel of restriction to $I_{F_w}$ into account. The calculation measures the discrepancy between the local conditions. Whether a particular global pair has nonzero refined cup and admits a lift unramified over $F$ remains undetermined by this example.

## The degree-$3^{12}$ example

For $C_s:y^2=x^3-s^2x$ with $s=907,2339$, one can remove relative ramification away from 3 directly. In this example $K=\mathbf Q(\sqrt{907\cdot2339})$ has class number one. Both curves have additive reduction at 2 with Tamagawa number two. At each of $907,2339$, the curve with that parameter has additive reduction with Tamagawa number four, and the other curve has good reduction.

Write $S=\{\infty,2,3,907,2339\}$. The twisted Weil cup of any pair of Selmer cocycles is locally trivial. At a place with $\chi$ trivial, the two Kummer images agree under a twisting isomorphism and are self-annihilating. At a place with $\chi$ nontrivial, local duality gives $H^2(\mathbf Q_v,W)=0$. Poitou–Tate duality identifies the dual of the localization kernel in $H^2(G_{\mathbf Q,S},W)$ with the locally trivial classes in $H^1(G_{\mathbf Q,S},\mathbf F_3\otimes\chi)$. Their restrictions to $K$ are everywhere unramified characters. Class number one kills them, and restriction is injective because $[K:\mathbf Q]=2$. Thus each cup has a global primitive unramified outside $S$. [Milne, *Arithmetic Duality Theorems*, I.4.10](https://jmilne.org/math/Books/ADTnot.pdf#page=65)

At either odd bad prime the additive curve has trivial local Kummer image, since its component group and the residue characteristic are prime to three. Choose the zero cocycle for that curve and an unramified representative for the good curve. Their local cup vanishes identically, giving a lift with zero central coordinate. Here $H^1(\mathbf Q_q,W)=0$. Indeed the quadratic character is tamely ramified, so the tame inertia generator acts as $-1$ on $W$. Both its invariants and its coinvariants vanish, and wild inertia is pro-$q$. Thus a global lift agrees with the chosen local lift up to coboundary after changing local representatives. Its restriction over $F_w$ is unramified.

At 2 both horizontal classes are local coboundaries. After making them zero, the only coordinate left is a class in $H^1(\mathbf Q_2,\mu_3)=\mathbf Q_2^\times/\mathbf Q_2^{\times3}$, generated by 2. Here 2 splits in $K$. Choose $\alpha$ generating one of the primes above 2. The Kummer class of $\alpha/\bar\alpha$ is anti-invariant and descends uniquely to $H^1(\mathbf Q,W)$ by restriction and inflation. Its two valuations above 2 are $1,-1$, and it is a unit away from 2. It therefore supplies any required central correction at 2 and is unramified away from 2 and 3. Apply this correction independently to each cross cup.

For completeness, put $R_k(s)=\#\{(a,b,c)\in\mathbf Z^3:a^2+2b^2+kc^2=s\}$. For the two primes the pairs $(R_{32},R_8)$ are $(36,36)$ and $(132,228)$. Both give the coefficient $R_{32}-R_8/2=18$. Tunnell's central-value formula and rank-zero CM BSD give $|\Sha(C_s)|=(18/2)^2=81$ in each case. The perfect alternating Cassels–Tate pairing gives at least two independent 3-Selmer classes on each curve. [Tunnell, Theorem 3 and the odd squarefree case](https://sites.math.rutgers.edu/~zeilberg/EM22/JT1983.pdf#page=7) · [Burungale–Flach, Corollary 2](https://arxiv.org/pdf/2206.09874#page=5)

The 3-division field of $C_{907}$ has group the order-16 nonsplit Cartan normalizer. It is unramified at 2339, so it is disjoint from $K$. Their compositum is $F$ since the two representations differ by $\chi$. Thus $[F:\mathbf Q]=32$. The two residual modules $V,V'$ are irreducible with scalar endomorphisms and inequivalent, since the nonidentity automorphism of $F/\mathbf Q(C_{907}[3])$ acts on them with opposite signs. Restricting the two chosen classes of each curve to $F$ preserves independence because $3\nmid32$. The image in $V^2\oplus(V')^2$ is the whole translation group. Indeed, by semisimplicity any proper image would yield a scalar linear relation in one of the two pairs. The four central coordinates, one for each cross cup, are generated separately by commutators of translations supported in one copy of each module, by perfectness of the Weil pairing. This gives a nonabelian extension of relative degree $3^{8+4}=531441$ unramified at every finite prime of $F$ away from 3. This is an existence proof. [Residual modules and scalar centralizers, Note 39](39-paired-three-selmer-groups.md)

## The two periods on the benchmark family

For the displayed benchmark curve $E=B^{(d)}$, retain the notation $D=2d$, $x=29^b$, $u=13x$, $s=\sqrt{1+u^2}$ and $N=96512d^2$. The three real roots of the cubic for $B$ are $0,-\sqrt D(s-1),-\sqrt D(s+1)$. Put $k^2=2/(s+1)$ and $k'=\sqrt{1-k^2}$. The primitive real and imaginary period lengths of $B$ are respectively $2K(k)/\sqrt{\sqrt D(s+1)}$ and $2K(k')/\sqrt{\sqrt D(s+1)}$, where $K$ is the complete elliptic integral. As $k\to0$, $K(k)\sim\pi/2$ and $K(k')=\log(4/k)+o(1)$. Twisting by $d$ divides both lengths by $\sqrt d$ for the minimal differentials in this family. Thus
$$
 |\Omega^+(E)|\asymp N^{-3/8}x^{-1/2},\qquad
 |\Omega^-(E)|\asymp N^{-3/8}x^{-1/2}\log(2x).
$$
The full real period on this two-component curve differs from the primitive real period by a factor of two. [Minimal differential and period area, Note 9](09-quartic-twist-and-bennett-skinner-frey.md) · [Twist period conventions, Note 26](26-opposite-sign-benchmark-twists.md)

For an odd fundamental twist $m$ coprime to $2N$ with $|m|\asymp X=N^{3/4-\kappa}$, let $C_m$ be its finite Tamagawa product. Define $S^{\rm an}$ as the rank-zero BSD expression for $|\Sha|$ divided by the square root of the conductor. The conductor is $Nm^2$, the torsion order is bounded, and the negative twist uses the imaginary period. At $x\asymp N$ this gives
$$
 S^{\rm an}(E_m)\asymp
 \frac{N^{\kappa/2} L(E_m,1)}{C_m\lambda_m(x)},\qquad
 \lambda_m(x)=
 \begin{cases}1&m>0,\\ \log(2x)&m<0.\end{cases}
$$
In this range a threshold $S^{\rm an}\ge N^{\kappa/2-\eta}$ corresponds, up to fixed factors, to $L(E_m,1)\ge C_m\lambda_m(x)N^{-\eta}$. The logarithm can be absorbed in a positive power loss. At the same fixed exponent it stays in the negative-sign denominator, even with bounded $C_m$. These calculations provide the period powers and the normalization of the threshold. A lower count of twists meeting it requires a separate central-value estimate.

## Reproducing the arithmetic

The following PARI/GP commands compute the local data, certify both class groups, verify a generator of a prime above 2 in the second field, and compare the two periods at $b=3$. The period ratios in the last line both agree with one to eleven decimal places. [Executable PARI/GP checks](../scripts/two_twist_local.gp)

```gp
D=3085349; A=ellinit([0,-7,0,6,0]); B=ellminimalmodel(elltwist(A,D));
for(i=1,2,E=[A,B][i];print([ellglobalred(E)[1],vector(4,j,elllocalred(E,[2,3,5,D][j])[4]),ellap(E,5),valuation(E.disc,5)]))
K=bnfinit(x^2-x+(1-D)/4,1); P=idealprimedec(K,5);
print([K.cyc,bnfcertify(K),vector(2,i,bnfisprincipal(K,P[i],0))])
for(i=1,2,t=[907,2339][i];E=ellinit([0,0,0,-t^2,0]);print([t,vector(2,j,elllocalred(E,[2,t][j])[4]),vector(2,j,2*qfrep(matdiagonal([1,2,[32,8][j]]),t,0)[t])]))
K=bnfinit(x^2-x-530368,1); P=idealprimedec(K,2); a=bnfisprincipal(K,P[1],3)[2];
print([K.disc,K.cyc,bnfcertify(K),nfeltnorm(K,a),vector(2,i,idealval(K,a,P[i]))])
u=13*29^3; d=80420113; D=2*d; Y=25; E=ellinit([0,2*Y*D,0,u^2*D,0]);
print([real(E.omega[1])*sqrt(u)*D^(1/4)/Pi,abs(imag(E.omega[2]))*sqrt(u)*D^(1/4)/log(8*u)])
```
