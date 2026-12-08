# Signed integer abc and a finite set of exceptional pairs

For coprime odd integers $0<s<r$ with $3\nmid rs$, define
$$
J=\operatorname{rad}(rs(r-s)(r+s)),\qquad
D=\operatorname{sf}(r^4+s^4),\qquad W=J\sqrt D .
$$
Here $\operatorname{sf}(m)$ is the unique squarefree $D$ such that $m=Dz^2$ for a positive integer $z$.

**Theorem.** Signed integer abc is equivalent to the following assertion. For every real $\varepsilon>0$, there are only finitely many admissible pairs $(r,s)$ satisfying
$$
J\sqrt D<r^{4-\varepsilon}.
$$
Finiteness here ranges over all heights and all squarefree $D$ at once. **Proving this finiteness is open.** The implication from finiteness to signed integer abc and its converse are both kernel-verified. [The equivalence](../lean/WeightedEndpoint.lean) · [Exact definitions and quantifiers](../lean/WeightedDefs.lean)

## The two transfers

From integer abc, apply the positive form to the primitive triple $s^8+(r^8-s^8)=r^8$. Its radical $R$ satisfies $R\le4r^4W$ by factoring $r^8-s^8$, and $R\le r^{24}$. Taking abc with exponent loss $\varepsilon/24$ gives $r^{4-\varepsilon}\le C_\varepsilon W$ uniformly. [Forward proof](../lean/WeightedForward.lean)

Conversely, given any primitive positive $a+b=c$ with $c>2$, one can choose an admissible pair with $c\le2r$, $r\le2c$ and $J\le8c\operatorname{rad}(abc)$. Since $\sqrt D\le2r^2$, the uniform weight inequality with exponent loss $\delta$ gives $r^{1-\delta}\le32C_\delta\operatorname{rad}(abc)$. Set $\delta=\varepsilon/(1+\varepsilon)$ and handle $c\le2$ directly. The signed statement follows by the positive-to-signed equivalence. [Choice of pair](../lean/WeightedReverse.lean) · [Height and exponent transfer](../lean/WeightedReverseHeight.lean) · [Signed equivalence](../lean/Iut/Abc/Classical.lean)

To pass from the uniform inequality to finiteness at $\varepsilon$, apply it at $\varepsilon/2$. Every exceptional pair then satisfies $r^{\varepsilon/2}< C_{\varepsilon/2}$, which bounds both coordinates. Conversely, if the set is finite, absorb its finitely many ratios $r^{4-\varepsilon}/W$ into the constant. Every other pair already satisfies the inequality with constant one. [Finiteness proof](../lean/WeightedFinite.lean)

## A genuine exception and the counting gap

At $(r,s)=(7,1)$, $J=42$, $D=2402$ and $W^2=4{,}237{,}128$. The exact inequality $4{,}237{,}128^8<7^{63}$ puts this pair in the exceptional set for $\varepsilon=1/16$. Even a strong count of pairs below a fixed weight cutoff leaves the moving threshold $r^{4-\varepsilon}$ to control. A separate Lean example uses abstract heights and weights both equal to $n^2$. The weights have at most $\sqrt T$ positive indices below $T$, yet the height squared divided by the weight is unbounded. [Verified exception](../lean/WeightedExample.lean) · [Counting example](../lean/WeightedCountingGap.lean)

## A separate conditional deduction through IUT

The LANA Project proves that its Corollary 3.12 variant implies positive integer abc. The premise asserts the variant for the concrete data attached to **every** initial theta datum. The signed corollary below has exactly the same premise. The proof of that premise is open in the cited formalization. [LANA statement and proof, lines 13–36](https://github.com/lana-agents/iut/blob/cc0b3f63d7028561f4f2bcf53d364d73acc45549/Iut/MainTheorem.lean#L13-L36) · [Signed corollary](../comparisons/iut/ConditionalABC.lean)

```lean
theorem conditionalIntegerABC (h : Cor312VariantHolds) : ClassicalABCInt :=
  classicalABCInt_of_nat (classicalABC_of_variant h)
```

The finite-exception theorem above uses Mathlib and the project's elementary transfers. The IUT comparison has its own dependency and replay. With Lean 4.32.0 on the path, build `Iut.MainTheorem` in the upstream checkout at `cc0b3f63d7028561f4f2bcf53d364d73acc45549`, then run the following command from this repository. [Replay script](../comparisons/iut/verify.py) · [Compiler and kernel output](../comparisons/iut/VERIFICATION.txt)

```sh
python3 comparisons/iut/verify.py /path/to/built/iut
```
