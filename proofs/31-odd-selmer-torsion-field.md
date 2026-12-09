# Odd Selmer bounds from the field of one torsion point

Fix $j\ge0$, $b=227+256j$, $z=13\cdot29^b$, and $1+z^2=2dY^2$ with $d$ squarefree and $Y>0$. Let $E$ be either the negative odd witness $E_{D_-}$ or the positive even witness $E_{2t}$ from the mixed-sign construction, and let $N_E$ be **its own conductor**. For every odd prime $p$ one has the period-independent bound
$$
 \dim_{\mathbf F_p}\operatorname{Sha}(E/\mathbf Q)[p]
 \le \dim_{\mathbf F_p}\operatorname{Sel}_p(E/\mathbf Q)
 \le (p^2-1)\left(2+
       \frac{\log\!\big(\zeta(2)\operatorname{rad}(pN_E)(p^2-1)(p^2-p)\big)}{\log p}\right).
$$
In particular this is $O((p^2-1)(1+\log(2N_E)/\log p))$ with an absolute constant. The same proof applies to inert multiples retaining the two nonsplit multiplicative fibers and the stated Tamagawa types. The bound concerns elements killed by $p$. [Witnesses and local invariants](28-even-benchmark-twists.md) · [Inert multiples](27-inert-twist-multipliers.md)

## The integral image, including at 3 and 13

For this progression the Frobenius tests at $7,17,257$ exclude a rational stable line for every odd prime on Mazur's list of possible prime isogeny degrees. Quadratic twisting preserves stable lines, including when a test prime divides the twist. Hence $E[p]$ is irreducible for every odd $p$. Both witnesses have multiplicative reduction of geometric type $I_4$ at 13 and $I_{4b}$ at 29. [Isogeny argument and local data](09-quartic-twist-and-bennett-skinner-frey.md) · [Finite Frobenius tests](../lean/BennettSkinnerFrey.lean)

Over the unramified splitting field $K/\mathbf Q_{13}$ of degree at most two, let $q$ be the Tate parameter of $E$. Its normalized valuation is $v_K(q)=4$. In a basis of $T_pE$ obtained from compatible roots of unity and of $q$, elements of $G_{K(\mu_{p^\infty})}$ act by upper unipotent matrices. We show that their upper-right entries fill $\mathbf Z_p$. A closed subgroup of the additive group $\mathbf Z_p$ containing a unit is the whole group, so it suffices to show $q^{1/p}\notin K(\mu_{p^\infty})$. [Tate, *A review of non-archimedean elliptic functions*](https://people.math.harvard.edu/~ctm/home/text/others/tate/tate-unif/tate-unif.pdf)

For $p\ne13$ the cyclotomic extension is unramified at 13 and $4/p$ is not integral. For $p=13$, the extension $K(\mu_{13})/K$ is totally ramified of degree 12, so the normalized valuation of $q$ there is 48. Kummer theory gives degree 13 after adjoining $q^{1/13}$. The resulting splitting field over $K$ is nonabelian because conjugation on its order-13 subgroup is the surjective mod-13 cyclotomic character. If $q^{1/13}$ belonged to $K(\mu_{13^\infty})$, the splitting field would be abelian over $K$.

Let $e$ generate the fixed Tate line. Irreducibility modulo $p$ gives $g\in G_{\mathbf Q}$ such that $e,ge$ reduce to independent vectors. They form a $\mathbf Z_p$-basis. In this basis the subgroup just obtained supplies the full upper unipotent group, since $ge$ has unit image in $T_pE/\mathbf Z_p e$. Its $g$-conjugate supplies the full lower unipotent group. Both lie in the image of the normal cyclotomic kernel and together generate $\mathrm{SL}_2(\mathbf Z_p)$ by elementary row operations. The determinant is the surjective cyclotomic character by the Weil pairing. Thus
$$
 \rho_{E,p}(G_{\mathbf Q(\mu_{p^\infty})})=\mathrm{SL}_2(\mathbf Z_p),
 \qquad \rho_{E,p}(G_{\mathbf Q})=\mathrm{GL}_2(\mathbf Z_p).
$$
This integral argument works at $p=3$. It also verifies the cyclotomic image hypothesis (12.5.2) of Kato's Theorem 12.5(4), whose conclusion concerns zeta elements and height-one Iwasawa lengths. [Kato, Theorem 12.5(4)](https://www.numdam.org/article/AST_2004__295__117_0.pdf)

## Descent in degree $p^2-1$

Write $M=E[p]$, $L=\mathbf Q(E[p])$, choose $0\ne P\in M$, and put $F=\mathbf Q(P)$, adjoining both coordinates. The residual image gives $[F:\mathbf Q]=n=p^2-1$ and $[L:\mathbf Q]=g=(p^2-1)(p^2-p)$ by orbit-stabilizer. For instance at 3 these degrees are 8 and 48. The $x$-coordinate alone has degree 4 there, since it identifies $P$ with $-P$.

Restrict a class in $H^1(\mathbf Q,M)$ to $F$ and apply the Weil pairing $R\mapsto e_p(R,P)$. The resulting map to $H^1(F,\mu_p)=F^\times/F^{\times p}$ is injective. Indeed, after restriction to $L$ a class is a Galois-equivariant homomorphism $h:G_L\to M$, as $G_L$ acts trivially on $M$. If the paired class is zero over $F$, every value of $h$ pairs trivially with $P$. Equivariance gives the same conclusion for every conjugate of $P$. These span $M$, so $h=0$. Inflation-restriction leaves a class in $H^1(\mathrm{GL}_2(\mathbf F_p),M)$. The central element $-I$ acts trivially on group cohomology by inner conjugation and as minus one on coefficients, so this group vanishes for odd $p$. This is the one-orbit case of descent using the étale algebra of nonzero torsion points. [Schaefer–Stoll, §§3–5](https://www.mathe2.uni-bayreuth.de/stoll/papers/p-descent-long.pdf#page=5)

At every finite place $\ell$ the rational Tamagawa number $c_\ell(E)$ is a power of two. In particular at the nonsplit fibers $I_4,I_{4b}$ it equals two, even when $p\mid b$. At the moving primes the types are III* or $I_0^*$, with $c_\ell=2$ at the III* fibers and $c_\ell=2$ or $4$ at the $I_0^*$ fibers, and at 2 the types are III or III*. Schaefer–Stoll's local Kummer lemma for multiplication by $p$ therefore implies that every $p$-Selmer class restricts trivially to inertia at every $\ell\ne p$. Restriction to $F$ and pairing preserve this property. In local Kummer theory away from $p$, an unramified class has valuation divisible by $p$, since the value group is unchanged over a maximal unramified extension. [Local Tamagawa computation](28-even-benchmark-twists.md) · [Schaefer–Stoll, Lemma 4.5 and Proposition 4.6](https://www.mathe2.uni-bayreuth.de/stoll/papers/p-descent-long.pdf#page=7)

Let $S$ consist of the primes of $F$ above $p$ and let $F(S,p)$ denote the classes in $F^\times/F^{\times p}$ with valuations divisible by $p$ outside $S$. The image of the Selmer group lies in $F(S,p)$. Taking the ideal outside $S$ of a representative and dividing its exponents by $p$ gives the exact sequence
$$
 0\longrightarrow\mathcal O_{F,S}^\times/(\mathcal O_{F,S}^\times)^p
 \longrightarrow F(S,p)\longrightarrow\mathrm{Cl}(\mathcal O_{F,S})[p]
 \longrightarrow0.
$$
The $S$-unit theorem bounds the first dimension by $n+|S|\le2n$, including roots of unity. The last group's order is at most the ordinary class number $h_F$.

The torsion field $L$ is unramified outside $pN_E$ by the good-reduction criterion. For each place $v\mid\ell$ of $F$, its ramification index $e_v$ divides that of a completion of $L$, which in turn divides $g$ by the inertia subgroup formula. The local different exponent satisfies $d_v\le e_v-1+e_v v_\ell(e_v)$, also in wild residue characteristic. In the totally ramified part this is the valuation bound obtained from the leading term of the derivative of an Eisenstein polynomial, since the nonzero derivative terms have distinct valuations modulo $e_v$. Writing $f_v$ for the residue degree and summing $f_vd_v$ gives
$$
 \log|\operatorname{disc}F|\le n\big(\log\operatorname{rad}(pN_E)+\log g\big).
$$
Indeed $\sum_{v\mid\ell}e_vf_v=n$ and $\sum_{\ell\mid pN_E}v_\ell(g)\log\ell\le\log g$. [Serre, *Local Fields*, III §6, Remark 1 after Proposition 13](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Serre-Local.pdf#page=65)

Minkowski's ideal bound gives each ideal class an integral representative of norm at most $\sqrt{|\operatorname{disc}F|}$. The number of ideals up to that norm is at most $|\operatorname{disc}F|\zeta_F(2)$, and each rational Euler factor gives $\zeta_F(2)\le\zeta(2)^n$. Consequently $\dim\operatorname{Sel}_p(E)\le2n+\log h_F/\log p$ gives the asserted bound. For fixed $k$ one also has $\#\operatorname{Sha}(E)[p^k]\le p^{k\dim\operatorname{Sha}(E)[p]}$. Even a group $(\mathbf Z/p^a\mathbf Z)^2$ has $p$-torsion dimension two for every $a\ge1$, so an order estimate for the full $p$-primary group requires control of its exponent as well.

## Bounds for the full primary group with the period retained

For these rank-zero witnesses use the analytic nonvanishing input of the witness theorem, and write $\Omega_E=\int_{E(\mathbf R)}|\omega_E|$ for the full real Néron period. Conventions differing by the number of real components give the same odd valuations. Jetchev–Skinner–Wan's Theorem 7.2.1(i) is an unconditional implication from $L(E,1)\ne0$, irreducibility of $E[p]$, and good or multiplicative reduction at $p$. It gives
$$
 v_p(\#\operatorname{Sha}(E)[p^\infty])\le
 v_p\left(\frac{L(E,1)}{\Omega_E\prod_\ell c_\ell(E)}\right)
 =v_p\left(\frac{L(E,1)}{\Omega_E}\right).
$$
This includes 13 and 29. For $E_{2t}$ the odd additive primes omitted by this statement divide $dt$, and for $E_{D_-}$ they divide $d|D_-|$. Surjectivity excludes rational odd torsion. [Jetchev–Skinner–Wan, Theorem 7.2.1](https://arxiv.org/pdf/1512.06894#page=42) · [Analytic nonvanishing for the witnesses](28-even-benchmark-twists.md)

Equality holds at every odd good ordinary $p$, since at the distinct multiplicative prime 13 the Tate parameter of valuation four gives nontrivial residual ramification. This includes 3 whenever the twist is good there, since the base has $a_3=\pm2$ on the progression and an unramified quadratic twist preserves ordinarity. Skinner's multiplicative theorem gives equality also at 29 using 13, and at 13 when $13\nmid b$ using 29 and its Tate parameter of valuation $4b$. [Skinner–Urban, Theorem 2(a)](https://www.math.columbia.edu/~urban/eurp/MC.pdf#page=2) · [Skinner, Theorem C](https://msp.org/pjm/2016/283-1/pjm-v283-n1-p10-s.pdf#page=4)

There is a further equality at good supersingular $p$ if one takes Fouquet–Wan's preprint as an external input. Here $p\ge5$, so the local residual representation at $p$ is irreducible by the level-two fundamental characters and satisfies their first local hypothesis. At 13 the nonsplit multiplicative fiber supplies the nontrivial unramified quadratic twist of Steinberg, with ramified residual extension and $13\parallel N_E$. These are the remaining local conditions of Theorem 1.7 in weight two. Corollary 1.10 gives equality with the modular period. At a good prime the optimal curve's Manin constant is a $p$-unit, and transfer through the rational isogeny class changes the Néron period only by a $p$-unit since there is no rational $p$-isogeny. Hence the same equality holds with $\Omega_E$. All these full-order formulas retain $L(E,1)/\Omega_E$. A polynomial bound for the full odd order would be a separate input to the benchmark height comparison, which also involves the size of the central values. [Serre, §1.11, Proposition 12](https://wstein.org/sage_summer/bsd_comp/Serre-properties_galoisiennes_des_points_dordre_fini_des_courbes_elliptiques.pdf) · [Fouquet–Wan, Theorem 1.7 and Corollary 1.10](https://arxiv.org/pdf/2107.13726#page=7) · [Skinner, §3.3, comparison of periods](https://msp.org/pjm/2016/283-1/pjm-v283-n1-p10-s.pdf#page=29) · [Height comparison](28-even-benchmark-twists.md)
