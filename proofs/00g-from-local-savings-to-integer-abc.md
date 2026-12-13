# 00G · From local savings to integer abc

[Read the paper](../papers/from-local-savings-to-integer-abc.pdf) · [TeX](../papers/from-local-savings-to-integer-abc.tex) · [Lean endpoints](../upstream/direct/ABCStandalone.lean) · [Reproduce the check](../upstream/direct/README.md)

## The question

How does one turn a different small quantity at each prime into a single global bound? The construction here uses [OpenAI's proof of abc](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1). The new parameter choices and explicit conclusions are described in [00D–F](00d-asymmetric-radical-bounds.md). The Lean derivation starts with lower-level machinery from that proof. It imports neither of its two final theorem modules.

Write $Z=\max(|z_1|,|z_2|,|z_3|)$ and $P=\operatorname{rad}(|z_1z_2z_3|)$ for a triple of nonzero integers with sum zero and $\gcd(z_1,z_2)=1$. Set

$$
T(j)=2^{(2^{2^{50j}})^3}.
$$

For every $\varepsilon>0$, any integer $j\ge38$ with $1440000+1235716\varepsilon\le346573j\varepsilon$ gives

$$
Z<3^{T(j)}P^{1+\varepsilon}.
$$

For positive integers $p,q$ take $\varepsilon=p/q$. Above the cutoff $Z\ge3^{T(j)}$ we have the strict integer inequality $Z^q<P^{q+p}$. For example, $j=46$ works for $1/10$ and $j=420$ for $1/100$. These bounds remain far beyond enumeration.

## Where the arithmetic stops

For a nonzero integral matrix $S_i$, let $c_i$ be the gcd of the entries. Put $M=\min_i\|S_i\|_\infty$ in the maximum entry norm and $C=\operatorname{lcm}_i c_i$. With the usual local normalizations over the rationals,

$$
\sum_v \min_i\log\|S_i\|_v=\log M-\log C .
$$

Even one-by-one matrices can make this negative. The alternatives $[2],[3]$ give $C/M=3$. The product formula only follows one fixed rational number. One must explain how the alternatives are related.

The polynomial construction supplies that relation through a decoder. At each of many labels, it makes several products agree to high order in the local coordinates. At a selected label their common value is the identity to that order. The matrices are fixed integers. The decoder, its degree and the number of coefficients being tested can all change with the residue characteristic.

## Three forms of the comparison

1. **A strict increment.** Append a target with positive saving $\log(C/M)$ to a sufficiently cheap nonempty list of labels. Form $U$ by putting the transported differences of alternatives together. Under the full hypotheses, [PriceJump](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Cost/FinalAssembly.lean#L45-L91) says that appending the target raises a bounded scalar $P(U)$ by more than $1/m_*$. Here $P(U)$ denotes a tensor functional and $m_*$ a prescribed large integer.
2. **A shared index.** Insert a target probe once among $m-1$ ordinary factors, at each of the $m$ positions. Record the position at one site. If the increment failed, subtracting the best local alternative would give a [joint upper bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/HeightPrice/Spec.lean#L22-L36) for the value of the entire array. Decoding recovers the same index at three sites. The ideal excess is the semiperimeter of a triangle less one side, multiplied by $\log m$. To preserve enough of that excess one needs two rank estimates on the *same* error array. See [the proof](../papers/from-local-savings-to-integer-abc.pdf#page=5) for the role of the two cuts.

3. **A finite iteration.** There is only one target. For every auxiliary prime in a large interval it has a congruent cheaper replacement. The [replacement argument](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Price/RepeatedTarget.lean#L113-L163) lets one retain a gain greater than $1/(2m_*)$ on some cheap list. Maximize the price over lists of each length. The resulting sequence must exceed the available range after finitely many steps.

The first item states the central implication, the second explains what forces it, and the third uses it to finish the proof. A successful alternative proof would need to account for the varying characteristic, the cost of the old factors and the error estimates simultaneously.

## Audit

* [IntegerDirect](../upstream/direct/IntegerDirect.lean) and [IntegerPowers](../upstream/direct/IntegerPowers.lean) give the signed statements, the constant and the integer powers.
* [ABCStandalone](../upstream/direct/ABCStandalone.lean) includes the moving-square conclusion for every $b$ and every $h$, with no restrictions on the cofactor. This does not classify the exponents below $T(38)/6$.
* [The source manifest](../upstream/direct/sources.json) lists all 624 project modules used by this derivation. The [check record](../upstream/direct/VERIFICATION.txt) identifies the kernel replays completed. The proof uses OpenAI's tensor comparison throughout. It neither assumes nor establishes the separate [Corollary 3.12 input](15-integer-abc-and-finite-exceptions.md#a-separate-conditional-deduction-through-iut).
