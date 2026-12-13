# Pythagorean Right Triangles, Sparse Filters, and Iterated Doubling


---

## A sparse source test for the Euclidean transfer

For fixed $ε>0$, set $δ=ε/(4+3ε)$. For a primitive positive sum $a+b=c$, write $r_t=\operatorname{rad}(t)$, $R=r_ar_br_c$ and $P=\min(r_ar_b,r_ar_c,r_br_c)$. **Classical integer abc follows if there is a uniform triangle constant at exponent $1+δ$ on the following test alone.**

1. Generate sources satisfying $P^{3(1+ε)}≤c^2$.
2. For each, use one ordering $(u,v)$ of $(a,b)$ with $v$ odd. Either ordering is available for even $c$ and the even summand must be $u$ for odd $c$.
3. Require $(c^2+u^2)^2≤C_ε\operatorname{rad}(xyz)^{1+δ}$ for the selected triangle $(x,y,z)=(v(c+u),2cu,c^2+u^2)$.

The triple is the Euclidean construction in the original transfer. This test generates at most $X^{2/(3(1+ε))+o(1)}$ sources up to $c≤X$ for fixed $ε$, and does not require the radical of the remaining third entry to generate them. It is an infinite sufficient test. The unrestricted triangle equivalence and [integer abc](00-effective-abc.md) now give step 3. [Kernel-checked sufficient theorem](../lean/TransferPairs.lean) · [Earlier unrestricted triangle equivalence](../lean/PythagoreanABC.lean)

## Why the filter works

Pairwise coprimality gives $P^3≤(r_ar_b)(r_ar_c)(r_br_c)=R^2$. If the filter fails, $c≤R^{1+ε}$ already holds with constant one. If it passes, apply the selected branch estimate, $z^2≥c^4$ and $\operatorname{rad}(xyz)≤8Rc^3$. The absorption calculation from the archive gives $c≤K_ε R^{1+ε}$ with one uniform constant. The filter uses only two entries and is strictly weaker than testing whether the source itself violates constant one. In particular it describes an enumerable candidate set without assigning the source abc inequality as a hypothesis. The dyadic divisibility of $2cu$ alone gives no new polynomial exponent here.

## Counting the generated sources

Put $D=X^{2/(3(1+ε))}$. Choose which two entries attain the minimum and enumerate squarefree $d≤D$. Split its primes into disjoint supports for the two entries. There are at most $2^{ω(d)}$ choices. Enumerate integers up to $X$ on each support; the missing entry is determined by the additive equation and the two roles. Duplicates only improve the upper bound.

For fixed $s>0$ the number of positive integers at most $X$ supported on primes dividing $d$ is at most
$$
 X^s\prod_{p\mid d}(1-p^{-s})^{-1} ≤ X^s (1-2^{-s})^{-ω(d)}.
$$
This follows by summing $X^s/m^s$ over such integers, including all powers. Uniformly for $d≤X$, $ω(d)=O(\log X/\log\log X)$ because the product of $k$ distinct primes is at least $k!$. Consequently each $d$ yields at most $X^{2s+o(1)}$ pairs including the support partitions. Letting $s$ be arbitrarily small gives the stated exponent. This counts candidates; the time needed to certify the triangle estimate on all heights is a separate matter.

## What auxiliary radical savings buy

Set $A_u=(c+u)(c^2+u^2)$ and $E(m)=m/\operatorname{rad}(m)$. For each admissible branch the exact factorization is
$$
 \operatorname{rad}(xyz)=R\operatorname{rad}(c+u)\operatorname{rad}(c^2+u^2).
$$
Indeed $xyz=2uvcA_u$. The source already contains 2. Both auxiliary factors are odd and coprime to $c,u$. Modulo $v=c-u$ the factors reduce to $2u,2u^2$, which are units. Modulo $c+u$ the second reduces to $2u^2$, also a unit. Thus, writing $H=z^2$ and $t=u/c$,
$$
 \frac{H}{\operatorname{rad}(xyz)}=\frac cR\frac{1+t^2}{1+t} E(A_u).
$$
The middle factor lies between $2(\sqrt2-1)$ and $1$. A proposed triangle criterion that simply divides this excess by its exact auxiliary gain and compares it to a power of $R$ only restates the source requirement up to constants. The sparse test above instead asks the ordinary triangle estimate on independently generated two-entry supports.

For complementary choices $u+v=c$ with $(c,u)=1$, every common divisor of $A_u,A_v$ divides **15**, including multiplicities. Homogenizing the identity below gives a Bézout multiple of $15c^5$ for the two auxiliaries, each coprime to $c$:
$$
 (2t^2-7t+7)(1+t)(1+t^2)
 +(2t^2+3t+2)(2-t)(1+(1-t)^2)=15.
$$
The bound is attained at $(a,b,c)=(1,7,8)$. It does not force low excess on one branch. For example fix $u=1$ and choose even $c$ by CRT with $c=-1\pmod{7^k}$ and $2c=1\pmod{11^k}$. The first branch then has $7^k\mid c+1$ and the complementary branch has $11^k\mid 2c-1$. Both auxiliary excesses grow, on disjoint supports. These sources carry no established exceptional abc quality.

## Verification

`ABCFanout.TransferPairs.classicalABC_of_sparseTransfer` is the Lean implication from the exact selected-image hypothesis `SparseTransfer`. `pair_cube_le` proves the source filter and `common_aux_dvd_fifteen` proves the two-branch divisor bound. The counting estimate, exact radical factorization and CRT example above are paper proofs. The absorption lemma in the file is taken from the pinned `PythagoreanABC.lean`, where it is private.

With the pinned IUT Lake environment active and `PythagoreanABC.olean` on its standard search path, run `lean -DwarningAsError=true -o TransferPairs.olean TransferPairs.lean` followed by `LEAN_PATH=".:$LEAN_PATH" leanchecker --verbose TransferPairs`. Run `python3 check.py` for the finite control. Among the 9,512 unordered primitive sums up to $c=250$, **169** survive the pair filter at $ε=1/10$, including all **6** sources with $c>R^{11/10}$. The checker also verifies the exact auxiliary radical identity and the common-divisor bound on every admissible branch in the sample.


---

## Integer abc on triangles at any fixed duplication depth

For every fixed integer j≥0, ordinary integer abc is equivalent to its pointwise bound on the j-fold doubles of **all** primitive positive right triangles. Constants can depend on j and the exponent but are uniform over input triangles. A bound on selected fixed elliptic orbits or on a density-one set of input parameters does not supply this hypothesis.

**One step.** For a primitive triangle t=(x,y,z), write H=z², R=rad(xyz), d=|x²−y²| and Z=z⁴+4x²y². Its double has legs d² and 4xyz² and hypotenuse Z. Every prime of xyz remains in those legs. The odd integer d is coprime to xyz, since a common prime at z would give 2x²=0 modulo that prime. The odd integer Z is coprime to xyzd: at primes of xy it reduces to z⁴; at primes of z it reduces to 4x²y²; at odd primes of d it reduces to 8x⁴. Therefore the exact new radical is R′=R rad(d) rad(Z). In particular R′ divides R d Z. Writing E(n)=n/rad(n) yields the following exact gain in the height-to-radical ratio:

    (H′/R′)/(H/R) = E(d) E(Z) Z/(z²d) ≥ 1.

Here d≤z² and z⁴≤Z≤2z⁴. Equivalently, if σ=2xy/z², the last geometric factor equals (1+σ²)/√(1−σ²). These formulas include both leg orderings. Earlier primitive duplication

**Iteration.** If t_j=(x_j,y_j,z_j) is the result after j steps and D=4^j, the absolute defect satisfies H_j/R_j≥H/R and the height obeys

    H^D ≤ H_j ≤ 4^((D−1)/3) H^D,      2H_j ≤ (2H)^D.

Indeed H⁴≤H′≤4H⁴, and 2H′≤(2H)⁴. The height constants reflect the recurrence, so the gain in absolute defect alone does not preserve the fractional logarithmic defect. The geometric factors also telescope: if b_i=√(x_i y_i)/z_i, their product equals 2^j b₀/b_j. This follows from b_(i+1)=2 b_i z_i²d_i/z_(i+1), giving the unconditional lower bound 2^j√(2xy)/z since b_j≤1/√2.

**Pointwise implication with constants.** Fix ε>0 and any depth rule j(t). Suppose a single C>0 satisfies, for every primitive input,

    H_j ≤ C R_j^(1+δ_j),      δ_j = ε/[2·4^j·(1+ε)].

Then H≤C^(1+ε) 2^ε R^(1+ε) for every input. In fact R_j≤H_j², H R_j≤H_j R, and H_j≤(2H)^D. Combining gives H≤CR(2H)^(ε/(1+ε)), which yields the claim. For fixed j, the target bound is provided by abc on that image, using its one fixed positive exponent δ_j and replacing C by max(1,C). The resulting bound is the archive's SquareTripleABC, equivalent to Iut.ClassicalABC. In the converse direction ordinary abc applies to every image, since each step preserves primitivity. For a varying depth the uniform C in the hypothesis is essential to this deduction.

**Machine-checked scope.** In DeepTransfer, Triple.one proves preservation of validity, R′ dividing R d Z, the one-step cross-multiplied defect inequality and 2H′≤(2H)⁴; Triple.depth proves these last two comparisons through arbitrary depth. variable_depth proves the stated variable-depth implication with its explicit constant. classicalABC_iff_image proves the equivalence with Iut.ClassicalABC for every fixed j. The exact radical equality, refined geometric gain and sharper factor 4^((D−1)/3) above are written consequences. The finite checker verifies exact radical and gain equalities on all 22 parameter pairs through m=10, and primitivity and height comparisons on 518 pairs through m=50 to depth four. [Lean source](../lean/DeepTransfer.lean) · Lean receipt · Finite receipt

For replay in the pinned Lean 4.32 project, with PythagoreanABC and its imports available in the project build, src and prev pointing to this directory and the round-15 doubling directory, and out an existing absolute temporary directory:

    lake env bash -c 'export LEAN_PATH="$3:$LEAN_PATH"; lean -DwarningAsError=true -R "$2" -o "$3/TriangleStep.olean" "$2/TriangleStep.lean" && lean -DwarningAsError=true -R "$1" -o "$3/DeepTransfer.olean" "$1/DeepTransfer.lean" && leanchecker --verbose DeepTransfer' _ "$src" "$prev" "$out"
    python3 "$src/check.py" | cmp - "$src/check.txt"
