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
Finiteness here ranges over all heights and all squarefree $D$ at once. **This finiteness now follows from the [OpenAI proof of abc](00-effective-abc.md).** The [combined build](../upstream/ABCChecked.lean) proves it and gives a finite search at every positive rational loss. The implication from finiteness to signed integer abc and its converse are both kernel-verified. [The equivalence](../lean/WeightedEndpoint.lean) · [Exact definitions and quantifiers](../lean/WeightedDefs.lean)

## The two transfers

From integer abc, apply the positive form to the primitive triple $s^8+(r^8-s^8)=r^8$. Its radical $R$ satisfies $R\le4r^4W$ by factoring $r^8-s^8$, and $R\le r^{24}$. Taking abc with exponent loss $\varepsilon/24$ gives $r^{4-\varepsilon}\le C_\varepsilon W$ uniformly. [Forward proof](../lean/WeightedForward.lean) · [Sharper bound $R\le r^4 W$](../lean/WeightedOddRadical.lean)

Conversely, given any primitive positive $a+b=c$ with $c>2$, one can choose an admissible pair with $c\le2r$, $r\le2c$ and $J\le8c\operatorname{rad}(abc)$. Since $\sqrt D\le2r^2$, the uniform weight inequality with exponent loss $\delta$ gives $r^{1-\delta}\le32C_\delta\operatorname{rad}(abc)$. Set $\delta=\varepsilon/(1+\varepsilon)$ and handle $c\le2$ directly. The signed statement follows by the positive-to-signed equivalence. [Choice of pair](../lean/WeightedReverse.lean) · [Height and exponent transfer](../lean/WeightedReverseHeight.lean) · [Signed equivalence](../lean/Iut/Abc/Classical.lean)

To pass from the uniform inequality to finiteness at $\varepsilon$, apply it at $\varepsilon/2$. Every exceptional pair then satisfies $r^{\varepsilon/2}< C_{\varepsilon/2}$, which bounds both coordinates. Conversely, if the set is finite, absorb its finitely many ratios $r^{4-\varepsilon}/W$ into the constant. Every other pair already satisfies the inequality with constant one. [Finiteness proof](../lean/WeightedFinite.lean)

## A genuine exception and the counting gap

At $(r,s)=(7,1)$, $J=42$, $D=2402$ and $W^2=4{,}237{,}128$. The exact inequality $4{,}237{,}128^8<7^{63}$ puts this pair in the exceptional set for $\varepsilon=1/16$. Even a strong count of pairs below a fixed weight cutoff leaves the moving threshold $r^{4-\varepsilon}$ to control. A separate Lean example uses abstract heights and weights both equal to $n^2$. The weights have at most $\sqrt T$ positive indices below $T$, yet the height squared divided by the weight is unbounded. [Verified exception](../lean/WeightedExample.lean) · [Counting example](../lean/WeightedCountingGap.lean)

## Repeated factors outside a fixed set of primes

Put $A=rs(r-s)(r+s)$ and write $F=r^4+s^4=Dh^2$, with $D$ squarefree. The integer $L=(A/J)h$ counts excess prime multiplicity in the four linear factors and square factors in the quartic. Write $[n]_S$ for the part of $n$ supported on a fixed finite set $S$ of primes and $[n]_{\bar S}=n/[n]_S$.

**Corollary of the $p$-adic Subspace Theorem.** For every $\eta>0$, all admissible pairs satisfy

$$
W[L]_{\bar S}\gg_{S,\eta} r^{4-\eta}[JDh]_S .
$$

Indeed, $\Phi=AF$ splits into eight pairwise nonproportional linear forms over $\overline{\mathbf Q}$. Take $X,Y,X-Y,X+Y$ and the four forms $X-\zeta Y$ for $\zeta^4=-1$. Use these forms at infinity and at each prime in $S$. The product of their absolute values over these places is $[\Phi]_{\bar S}$. Schlickewei's theorem for eight forms in dimension two gives $[\Phi]_{\bar S}\gg_{S,\eta} r^{6-\eta}$. The finite union of exceptional rational lines contributes at most one primitive positive pair per line, which can be absorbed in the constant. Now $\Phi=L(JDh)$ and $JDh=W\sqrt F\le\sqrt2\,Wr^2$. Multiplying the lower bound by $[JDh]_S/(JDh)$ proves the claim. [Evertse, Theorem 11.1.3](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=3)

In particular, on a subfamily where $[L]_{\bar S}=r^{o(1)}$ for some fixed $S$, the exceptional set is finite for every $\varepsilon>0$. On an unbounded sequence with $W<r^{4-\varepsilon}$, the repeated factors outside every fixed $S$ would have to contribute $\gg_{S,\eta}r^{\varepsilon-\eta}$ for every $0<\eta<\varepsilon$. This fixed-set argument does not handle arbitrary movement of the repeated prime divisors. The effective estimate in [Note 00](00-effective-abc.md) allows all primes to vary.

A quantitative version gives at most $C_\eta^{1+|S|}$ pairs with $[AF]_{\bar S}<r^{6-\eta}$, independently of the sizes of the primes. With all primes unrestricted, the number of exceptions at loss $1/16$ through height $H$ is $O_\eta(H^{31/24+\eta})$. A separate pair of quadratic-residue tests rules out entire families of squarefree kernels at every height. [Proofs of both counting bounds](20-counting-moving-primes.md) · [Moving-prime and relative slope obstructions](21-moving-kernel-descent.md)

## A separate conditional deduction through IUT

The LANA Project proves that its Corollary 3.12 variant implies positive integer abc. The premise asserts the variant for the concrete data attached to **every** initial theta datum. The signed corollary below has exactly the same premise. The proof of that premise is open in the cited formalization. [LANA statement and proof, lines 13–36](https://github.com/lana-agents/iut/blob/cc0b3f63d7028561f4f2bcf53d364d73acc45549/Iut/MainTheorem.lean#L13-L36) · [Signed corollary](../comparisons/iut/ConditionalABC.lean)

```lean
theorem conditionalIntegerABC (h : Cor312VariantHolds) : ClassicalABCInt :=
  classicalABCInt_of_nat (classicalABC_of_variant h)
```

The equivalence above uses Mathlib and the project's elementary transfers. The proof of finiteness itself uses the [OpenAI sources](../upstream/README.md). The IUT comparison has its own dependency and replay. With Lean 4.32.0 on the path, build `Iut.MainTheorem` in the upstream checkout at `cc0b3f63d7028561f4f2bcf53d364d73acc45549`, then run the following command from this repository. [Replay script](../comparisons/iut/verify.py) · [Compiler and kernel output](../comparisons/iut/VERIFICATION.txt)

```sh
python3 comparisons/iut/verify.py /path/to/built/iut
```
