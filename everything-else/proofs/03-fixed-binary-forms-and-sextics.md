# Fixed Binary Sextics, G2 Six Linear Factors, and Three Neighboring Sums


---

## Integer abc on one fixed binary form

Set F(u,v)=uv(u−v)(u+v)(u²+v²). For primitive signed integer pairs with F≠0, put H=max(|u|,|v|) and S=rad(|F|). The following is equivalent to integer abc:

    For every δ>0 there is Kδ such that H⁴ ≤ Kδ S^(1+δ) for every such pair.

Equivalently, for every η>0 there is κη>0 such that S≥κη H^(4−η). For 0<η<4 take δ=η/(4−η); η≥4 is immediate. The sole excluded projective points are the rational zeros 0,∞,±1. Pairs arbitrarily close to those points are covered. Unrestricted primitive signed coordinates follow because |F| is unchanged under either sign change and under swapping the coordinates.

**Exact support and orientation.** With u>v>0, the primitive addition v⁴+(u⁴−v⁴)=u⁴ has radical S. For the reverse construction take the *summands* u,v of the source c=u+v, ordered by size. The only equal-summands primitive input is 1+1=2. Put R=rad(uvc) and Q=(u−v)(u²+v²). Then cQ=u⁴−v⁴ and S divides R·rad(Q). Consequently

    cS+v⁴R ≤ u⁴R,       (u⁴/S)/(c/R) ≥ u⁴/(u⁴−v⁴).

The multiplier is the exact geometric factor obtained before taking the radical of Q or accounting for shared primes. The exact full multiplier is [u⁴/(u⁴−v⁴)]·[RQ/S]. In particular the loss in absolute height-to-radical ratio is zero for this orientation and the ratio strictly increases. The calculation works unchanged near v/u=0 or 1. In the first limit, u⁴/(u⁴−v⁴) approaches 1; in the second it grows without bound.

For explicit uniform constants take K=max(1,Kδ). Since Q≤c³, S≤Rc³. The displayed defect inequality and the form bound give c≤K R S^δ≤K R^(1+δ)c^(3δ). At δ=ε/(4+3ε) this gives c≤K^((4+3ε)/4)R^(1+ε). Increasing the constant to 2 if needed includes the equal-summands input. In the forward direction the original abc constant at the same δ works directly. Round 11 already treated general fixed powers on the oriented pairs (c,min(a,b)); the Lean equivalence reuses that theorem for its reverse direction. The single signed form, support identity and stronger summand-oriented inequality are proved here. The exact no-loss implication above provides an alternative proof of the reverse direction with its own constant.

**Four points.** Choose the four integers 0,v,u,u+v. Their six distances are v,u,u+v,u−v,u,v. Thus their product has exactly the radical of v²(u²−v²)u². Requiring u²≤K rad(product)^(1+δ) uniformly over this family for every δ>0 is equivalent to abc. Using their diameter u+v in place of u changes the constant by at most 4. In the source orientation the only extra possible primes divide u−v. Writing S₂ for the distance-product radical gives cS₂+v²R≤u²R. This is a restriction to this explicit family of quadruples; it gives no estimate on the diameter of an arbitrary primitive quadruple.

**Verification.** QuarticForm.lean proves radical_image, no_loss, integerABC_iff_signed, fourPoint_radical, fourPoint_no_loss and classicalABC_iff_fourPoint. All six printed theorems use only the standard axioms. The standalone arithmetic checker tests both identities and sign symmetries on every coprime positive pair through u=80. [Lean module](../lean/QuarticForm.lean) · Lean receipt · Numerical receipt

Run python3 replay.py. Outside the archive set MATHLIB_DIR to the built Mathlib checkout at revision 81a5d257c8e410db227a6665ed08f64fea08e997 and put Lean 4.32.0 tools lean and leanchecker on PATH. The script builds the bundled Iut.Abc.Classical and PowerPairs dependencies, QuarticForm, Orientation761 and DeterminantRepulsion into a fresh directory, checks the axiom receipts, and independently kernel-replays each module. The bundled IUT source carries the original license.

## The local obstruction at 761

For the squarefree area (31201=41 × 761), `Orientation761.area` checks the positive rational right triangle with legs (113160/133,101213/1380) and hypotenuse (156739921/183540). Its area is exactly 31201.

`gaussian_obstruction` starts with integers (z,s) such that (761 ∤  z). It rules out every factorization of (z^2+is) as a fourth-root unit times (19±20i), times (5±4i), times a Gaussian square. The two signs are independent. Evaluating at both roots (i=±39) kills the first factor in one residue map and gives 38 in the other. Adding the two evaluations gives (2z^2). The other factor evaluates to 161 or 610, each with 380th power (-1), whereas 19 has 380th power 1. The contradiction is `local_obstruction`.

This certificate takes the indicated Gaussian factorization as the descent input. The implications from coprimality and the norm equation to that factorization, and from triangle primitivity to (761 ∤  z), are covered by the accompanying written argument.

## Repulsion for a shared squared prime

For integer vectors $(u,v)$ and $(a,b)$, `DeterminantRepulsion.norm_product` shows that any divisor $M$ of their nonzero determinant satisfies $M^2\le(u^2+v^2)(a^2+b^2)$. The proof uses the identity expressing this product as the sum of the squares of the determinant and dot product.

In `prime_square_gap`, take $M=p^2$ and let $(a,b)$ be an integral transform of $(x,y)$ with $a^2+b^2\le 2(x^2+y^2)$. The conclusion is $p^4\le 2(u^2+v^2)(x^2+y^2)$. The module requires only these determinant and norm hypotheses. The application proving that two distinct primitive octic inputs with a shared eligible squared prime yield such a transform is in the repulsion proof.


---

## A pointwise abc criterion for six rational linear factors

For coprime positive integers $v,t$, set $c=2v+t$ and
$$F=vt(v+t)(2v+t)(3v+t)(3v+2t),\qquad E(n)=n/\operatorname{rad}(n).$$

**Integer abc is equivalent to the following single estimate:** for every $\epsilon>0$ there is $C_\epsilon$ such that
$$ E(F)\le C_\epsilon\,vt\,c^\epsilon\qquad\text{for every such }v,t.$$
Equivalently $\operatorname{rad}(F)\gg_\epsilon c^{4-\epsilon}$. The six linear factors are the six positive roots of the rank-two root system of type $G_2$ in simple-root coordinates. The proof uses the elementary Frey identity from round 13. Round 18 used a sextic with a quadratic irreducible factor. This presentation pairs two primitive additions and makes the precise allowance at the two boundary directions explicit. It is an equivalence with an open estimate.

The four interior forms give a version in which only distinct endpoint primes appear in the allowance. Put $U=(v+t)(2v+t)(3v+t)(3v+2t)$. Then **integer abc is equivalent to**
$$ E(U)\ll_\epsilon \operatorname{rad}(vt)\,(2v+t)^\epsilon.$$
Indeed $U\equiv 2t^4\pmod v$ and $U\equiv18v^4\pmod t$, so
$$\gcd(vt,U)=\gcd(v,2)\gcd(t,18),\quad h=\operatorname{rad}(\gcd(vt,U))=\gcd(v,2)\gcd(t,6)\le6.$$
The exact conversion factor is $E(F)/(vt)=h E(U)/\operatorname{rad}(vt)$. Thus one can test the total excess of four positive, comparable forms against the squarefree support of just the two boundary coordinates. By the involution it also suffices to test the half-range $t^2\le3v^2$, since the two slopes $t/v$ and $3v/t$ have product 3, identical sextic radical and comparable heights.

There is also an exact formula using the four individual excesses. The determinants of the four coefficient vectors $(1,1),(2,1),(3,1),(3,2)$ have absolute value one except for the first/third pair (two) and the third/fourth pair (three). On a primitive input the first/third pair share 2 precisely when $v,t$ are odd, and the third/fourth pair share 3 precisely when $3\mid t$. Combining these overlaps with $h$ yields
$$ E(F)=2\gcd(3,t)^2 E(v)E(t)\prod_{L\in\{v+t,2v+t,3v+t,3v+2t\}}E(L). $$
Here the product runs over the four displayed forms, counted with their labels. In particular the total multiplicative credit from repeated supports across different factors is exactly 2 or 18. The unknown part is repeated powers inside the four individual values.

## The paired additions

From a primitive sum $a+b=c$ with $a>b$ take $v=b$, $t=a-b$. The one equal-summand case is $(1,1,2)$. Put
$$ N=v(v+t)c,\qquad P=t(3v+t)(3v+2t),\qquad g=\gcd(t,3). $$
The companion sum has ordered summands $(3v+t)/g$ and $t/g$ and height $c'=(3v+2t)/g$. They are coprime because $\gcd(3v+t,t)=g$. On parameters this is $(v,t)\mapsto(t/g,3v/g)$; applying it twice returns $(v,t)$. In fact $\gcd(3v/g,3)=3/g$, since $3\mid t$ implies $3\nmid v$. The heights satisfy $c/2\le c'\le2c$. Exactly one member has $3\mid N$: when $3\mid t$ all three source entries are units, and when $3\nmid t$ one of $v,v+t,2v+t$ vanishes modulo 3.

**Exact overlap.** $\gcd(N,P)=2$. In the Frey identity below $N=2e$ and $P=2d$. If a prime divides both $d$ and $e$, the identity forces it to divide $K$. But $K$ is coprime to $N$: with $x=v,y=v+t$, reduce $K=x^2+xy+y^2$ modulo $x,y,x+y$ separately. This proves the claimed gcd. The radical of $P$ equals that of the companion's product $P/g^3$: if $g=3$ then the normalized companion still contains the prime 3. Thus
$$\operatorname{rad}(F)=\tfrac12\operatorname{rad}(N)\operatorname{rad}(P/g^3).$$
The involution interchanges the two radical factors. Absolute scale changes by a factor at most 27 on $F$: $F(v,3k)=27F(k,v)$ and $F(t,3v)=27F(v,t)$.

## Both directions, including constants at the boundary

Writing $r=v/c\in(0,1/2)$ gives the exact expression
$$ F=vt c^4(1-r^2)(2-r),\qquad
\frac98 vt c^4\le F\le 2vt c^4.$$
The endpoint constants follow by monotonicity and are sharp as $t=1,v\to\infty$ or $v=1,t\to\infty$. This proves the equivalence between the excess and radical versions.

Assume abc. Choose the member with $3\mid N$. For $x=v$, $y=v+t$ put $K=x^2+xy+y^2$, $e=N/2$, $d=P/2$. Then $d^2+27e^2=K^3$. Its two left summands are coprime: $e$ and $d$ are coprime by the argument above, and $3\mid N$ implies $3\nmid K$ and hence $3\nmid d$. Its radical is at most $K\operatorname{rad}(F)$ since all primes of $3de$ occur in $F$. Also $3c^2/4\le K\le c^2$. If the abc constant at allowance $\delta$ is $A_\delta\ge1$, this gives
$$\operatorname{rad}(F)\ge (27/(64 A_\delta))^{1/(1+\delta)}c^{6/(1+\delta)-2}.$$
Given $0<\epsilon<1$, choose $\delta=\epsilon/6$. The exponent is at least $4-\epsilon$. For the other member use the same radical and $c'\ge c/2$; a factor $2^{-4}$ suffices. Larger allowances follow by weakening.

Conversely, $\operatorname{rad}(F)\le P\operatorname{rad}(N)$ and
$$P=t c^2(1+r)(2-r)\le\tfrac94 t c^2,\qquad P\le2c^3.$$
For the second bound write $P/c^3=(1-2r)(1+r)(2-r)=2-3r-3r^2+2r^3\le2$. Thus if $\operatorname{rad}(F)\ge B_\eta c^{4-\eta}$, every individual sum satisfies
$$ \operatorname{rad}(N)\ge \max\{B_\eta c^{1-\eta}/2,\ 4B_\eta c^{2-\eta}/(9t)\}.$$
Taking $\eta=\epsilon/(1+\epsilon)$ gives ordinary $c\ll_\epsilon\operatorname{rad}(N)^{1+\epsilon}$, with the constant $(2/B_\eta)^{1+\epsilon}$ enlarged for $(1,1,2)$. When $a-b$ is small the second bound is stronger. This uses a pointwise estimate at the actual source and its companion.

## What simultaneous square factors can defeat

For any finite list of nonconstant integer polynomials $P_i$ having distinct chosen simple-root primes $p_i$, and positive weights $\theta_i$ summing to one, there are arbitrarily large integers $n$ such that $E(|P_i(n)|)\gg n^{\theta_i}$ simultaneously. For large $X$ put $h_i=\lceil\theta_i\log X/\log p_i\rceil$. Lift the chosen roots modulo $p_i^{h_i}$ and combine them by CRT; choose $n$ in $[M,2M)$ where $M=\prod p_i^{h_i}$. Then $X\le M\le X\prod p_i$ and $E(|P_i(n)|)\ge p_i^{h_i-1}$. Avoid the finitely many integer zeros by increasing $X$. For arbitrary translates use their integer roots. For the dyadic polynomials $n^{2^j}+1$ choose different primes $1\bmod 2^{j+1}$ and residues of exact order $2^{j+1}$. This uses the classical Dirichlet theorem and cyclicity of prime-field units; alternatively distinct suitable primes follow from the elementary Euclid argument using prime divisors of $A^{2^j}+1$ with $A$ divisible by two and every previously chosen prime.

On $b=1$ the five nonconstant factors of $F$ are $a-1,a,a+1,a+2,2a+1$. The argument realizes any allocation of shares on these five, forcing $E(F)\gg a$; distinct primes make the five guarantees multiplicative even when factors overlap. In particular a universal $E(F)\ll (vt)^{1-\eta}$ fails for every $\eta>0$. These CRT instances alone need not have $c>\operatorname{rad}(N)$.

**Even on strictly hard source sums.** Fix positive shares $\theta_0,\ldots,\theta_3$ summing to one and distinct odd primes $p_i>3$. Use the four forms $a+1,a-1,a+2,2a+1$ in this order. Choose a positive $U$ at the corresponding simple root modulo each $p_i$ by CRT and let $D=1+\prod p_i$. For growing $X$, choose $h_i$ as above. The element $D$ generates the units congruent to 1 modulo $p_i$ in $(\mathbb Z/p_i^{h_i})^\times$, by $v_{p_i}(D^m-1)=1+v_{p_i}(m)$. Hence the exponent $m$ in $a=UD^m$ can hit the required affine root modulo each $p_i^{h_i}$; the periods $p_i^{h_i-1}$ are coprime. Take $m$ between their product and twice their product. Then $\log a\asymp X$, $\operatorname{rad}(a)\le\operatorname{rad}(UD)$, and
$$\frac{a+1}{\operatorname{rad}(a(a+1))}\gg(\log a)^{\theta_0},\qquad
E(a-1),\ E(a+2),\ E(2a+1)\gg (\log a)^{\theta_1},\ (\log a)^{\theta_2},\ (\log a)^{\theta_3}$$
respectively. Since $E(a)\gg a$, multiplication of the four distinct local credits also gives $E(F)\gg a\log a$: every chosen $p_i$ is coprime to $UD$. Thus the boundary estimate fails with $\epsilon=0$ even when all three companion factors have unbounded excess at strictly hard source inputs. This construction establishes no fixed positive relative abc deficit.

## Verification

The Lean proof starts at the archive's signed integer statement `Iut.ClassicalABCInt`. The following three equivalences each quantify over every positive real allowance, with one positive uniform real constant for every pair of positive coprime natural coordinates.

| Theorem in `ABCFanout.SplitSextic` | Equivalent pointwise estimate |
| --- | --- |
| `integerABC_iff_sextic` | $c^{4-\epsilon}\le B_\epsilon\operatorname{rad}(F)$ |
| `integerABC_iff_excess` | $E(F)\le B_\epsilon vt c^\epsilon$ |
| `integerABC_iff_interior` | $E(U)\le B_\epsilon\operatorname{rad}(vt)c^\epsilon$ |

`excess_conversion` proves the exact identity underlying the last two estimates. Lean uses the absolute bound 36 on the overlap radical when choosing its existential constant. The exact gcd and the sharper numeric bound in the text give the same equivalences. The archive's signed/natural conversion, the branch with $3\mid t$, and the equal summand input $(1,1,2)$ are included. The CRT constructions and optional restriction to the half-range are written results.

[Integer equivalence and exponential estimates](../lean/SplitABC.lean) · [Excess equivalences](../lean/InteriorABC.lean) · [GCD and support proofs](../lean/SplitSextic.lean) · [Frey identity](../lean/FreyTransfer.lean) · [Signed abc definition](../lean/Iut/Abc/Classical.lean) · Dependency license

Run `python3 replay.py` for the integer controls, warnings-as-errors build and independent kernel replay. From an extracted packet set `MATHLIB_DIR` to the built pinned checkout and put Lean 4.32.0 on PATH. Replay receipt · Integer controls


---

## Integer abc from the three neighboring sums

Write $J(r,s)=(r+s)/\operatorname{rad}(rs(r+s))$ for a coprime positive pair. Center the three additions at any primitive sum $a+b=c$ with $a>b>0$. Each of its three unordered pairs of entries occurs in one other positive addition. Those neighboring triangles have heights $a$, $a+c$ and $b+c$, between $c/2$ and $2c$. Define their product of absolute defects by
$$ P(a,b)=J(a-b,b)\,J(a,c)\,J(b,c). $$

**Integer abc is equivalent to the following pointwise upper bound solely on the three other sums:** for every $\epsilon>0$ there is $B_\epsilon>0$ such that
$$P(a,b)\le B_\epsilon c^{-2+\epsilon}$$
for every such center. The exponent $-2$ is sharp. Along an explicit sequence $c^2 P(a,b)\gg(\log c)^{\log 5/\log15}$. The equivalence and sharpness leave the estimate with positive allowance open.

## Exact identities and the two implications

Put $t=a-b$, $R=\operatorname{rad}(abc)$, $N=abc$, $Q=t(a+c)(b+c)$ and $S=\operatorname{rad}(NQ)$. The six linear factors of $NQ$ form the split sextic in coordinates $v=b,t=a-b$. Write $g=\gcd(t,3)$, $E(n)=n/\operatorname{rad}(n)$ and $G=a(a+c)(b+c)$. Then
$$ P=\frac{G}{R^2\operatorname{rad}(t)\operatorname{rad}(a+c)\operatorname{rad}(b+c)}
=\frac{a}{t}\frac{E(t)E(a+c)E(b+c)}{R^2}
=\frac{G}{2g^2 R S}. $$
For the first equality, each addition is primitive, so its radical is the product of those of its three entries. Each of $a,b,c$ occurs twice. For the last equality, $a+c=(b+c)+t$ and $\gcd(b+c,t)=g$. Divide the three entries of $Q$ by $g$ to obtain a primitive addition. If $g=3$ exactly one of its normalized entries is divisible by 3 (reduce $k,b,2k+b,b+k$ modulo 3, with $k=t/3$ and $3\nmid b$). Indeed the normalized triple is $(k,b+k,b+2k)$, and exactly one is $0\bmod3$. Therefore the product of the three separate radicals of the raw entries of $Q$ is $g^2\operatorname{rad}(Q)$. Finally $\gcd(N,Q)=2$ by the Frey identity underlying the companion addition, so $R\operatorname{rad}(Q)=2S$. Round 20 proof and kernel-checked gcd

Since $c^3\le G\le4c^3$ (write $a/c\in[1/2,1]$), the last formula gives $P\asymp c^3/(RS)$ uniformly. Integer abc gives $R\gg_\delta c^{1-\delta}$ and its split-sextic equivalent gives $S\gg_\delta c^{4-\delta}$. Take $\delta=\epsilon/2$. Conversely $P\ge R^{-2}$ by the middle formula. The neighbor bound with allowance $2\delta$ gives $R\gg_\delta c^{1-\delta}$, equivalent to abc. The center $(1,1,2)$ is a single bounded case.

This does more than require one low-defect neighbor. If $P\ge1$ at centers with unbounded heights, the source sum or its Frey image has abc quality at least $7/5-o(1)$. Choose the member of the companion pair with $3$ in its source product, as in round 20. The resulting primitive Frey sum has height $H\asymp c^6$ and radical $R_F\ll c^2 S$ even after the swap, since the sextic radical is unchanged. Hence $R R_F\ll c^5/P$, while $cH\asymp c^7$. At least one of the two ratios $\log c/\log R,\log H/\log R_F$ is at least $\log(cH)/\log(RR_F)$. This is conditional on such large stars existing.

## Failure of one-step height descent

For a fixed $0\le\delta\le1$ let $J_\delta(r,s)=(r+s)^{1-\delta}/\operatorname{rad}(rs(r+s))$. The sole lower-height neighbor of the center is the subtractive Euclidean parent $(a-b,b,a)$. Their ratio is exactly
$$ \frac{J_\delta(a,b)}{J_\delta(a-b,b)}=
(c/a)^{1-\delta}\frac{\operatorname{rad}(a-b)}{\operatorname{rad}(c)}.$$
Along a run of subtractive steps with fixed small entry $b$, write $z_i=r+ib$, $\gcd(r,b)=1$. On the successive edges one has $J(z_i,b)=z_{i+1}/(\operatorname{rad}(b)\operatorname{rad}(z_i)\operatorname{rad}(z_{i+1}))$. Thus a small common radical in the middle can elevate two adjacent values. The following construction shows that checking the two outward directions as well still allows arbitrarily deep drops in the **value** across the edge of a two-vertex set.

Let $j\ge1$, $m=2\cdot15^j$, $A=2^m$. Take the adjacent triangles $T_-=(1,A-1,A)$ and $T_+=(1,A,A+1)$. Lifting $4^{m/2}-1$ at 3 and $4^{m/2}+1$ at 5 gives $v_3(A-1)=j+1$, $v_5(A+1)=j+1$. The odd-exponent binomial identity $v_p(U^h-V^h)=v_p(U-V)+v_p(h)$ for odd $p\mid U-V$, $p\nmid UV$, applies with $(U,V)=(4,1),(4,-1)$. Consequently $J(T_-)>3^j/2$ and $J(T_+)\ge5^j/2$.

Let $J_-=J(T_-)$, $J_+=J(T_+)$. The four exterior neighbors and their exact ratios are:

| Interior triangle | Exterior pair | Interior/exterior absolute defect |
| --- | --- | --- |
| $T_-$ | $(1,A-2)$ | $[A/(A-1)]\operatorname{rad}(A-2)/2$ |
| $T_-$ | $(A-1,A)$ | $[A/(2A-1)]\operatorname{rad}(2A-1)$ |
| $T_+$ | $(1,A+1)$ | $[(A+1)/(A+2)]\operatorname{rad}(A+2)/2$ |
| $T_+$ | $(A,A+1)$ | $[(A+1)/(2A+1)]\operatorname{rad}(2A+1)$ |

Each ratio exceeds $m/2$. For the four rows take a primitive divisor of $2^n-1$ with $n=m-1,m+1,2(m-1),2(m+1)$ respectively. Such a divisor has order $n$ and is at least $n+1$; in the last two indices it divides the corresponding plus factor. All indices exceed six, avoiding the Bang–Zsigmondy exceptions. For the first and third rows $A\pm2$ is twice the relevant odd factor. The same loss is at least $m/4$ if absolute defects are replaced by $J_\delta$, because adjacent heights differ by a factor at most two. The larger value of the two interior triangles is a local maximum (allowing ties) over its three incident directions. Thus even a two-step rule that insists on exiting this pair encounters an unbounded edge loss. This concerns local descent and absolute hardness; no member is proved to have a fixed positive relative abc deficit. [Elementary proof of Zsigmondy's theorem](https://bartmichels.github.io/files/zsigmondy_en.pdf)

## The zero-allowance endpoint fails on actual neighbors

At $T_-$ the three neighbors include $T_+$ and the first two exterior pairs above. The exterior pair $(1,A-2)$ has $J\ge1/(A-2)$ by bounding its two nontrivial radicals by their entries. For $(A-1,A)$ use $\operatorname{rad}(A)=2$ to obtain $J\ge1/[2(A-1)]$. Thus
$$ A^2 P(A-1,1)\ge \frac{A^2 5^j}{4(A-2)(A-1)} > \frac{5^j}{4}. $$
Since $\log A=2(\log 2)15^j$, this proves the stated logarithmic lower bound. The endpoint construction here needs only binomial lifting; Zsigmondy's theorem is used for the four local descent losses.

## Weighted averages

Under abc, for any fixed weights $w_i\ge0$ the product $\prod_i J_i^{w_i}$ is $\ll_{\epsilon,w_i} c^{-2\min_i w_i+\epsilon}$. Take the unweighted product to the power $\min_i w_i$ and bound each remaining individual factor by $O_\eta(c^\eta)$, with $\eta$ sufficiently small. The unweighted exponent cannot be obtained just by bounding the three factors individually.

## Reproduction and scope

`ABCFanout.FareyStar.integerABC_iff_neighbors` begins with the archive's signed integer abc proposition. `actual_neighbors` identifies the expression in the theorem with the product of the three realized absolute defects; the height and radical products in the intermediate log bound are defined on each input. The quantified equivalence, radical factorizations and absolute constants used for the transfer are checked in Lean. The local maxima, logarithmic endpoint and quality consequence are written proofs.

Run `python3 replay.py` for the integer controls, warnings-as-errors build and independent kernel replay. Outside the archive, set `MATHLIB_DIR` to the built pinned checkout and put Lean 4.32.0 on PATH. The four bundled dependencies reproduce the signed abc statement and the round-20 radical theorem. [Lean source](../lean/FareyStar.lean) · Integer checks · Replay
