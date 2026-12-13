# Applying the OpenAI proof to integer abc and the Mordell benchmark

[Paper 00](../papers/effective-abc-and-the-mordell-benchmark.pdf) · [TeX](../papers/effective-abc-and-the-mordell-benchmark.tex) · [Endpoint theorems](../upstream/ABCChecked.lean) · [Combined build instructions](../upstream/README.md) · [Replay](../upstream/VERIFICATION.txt)

For the smaller cutoffs obtained by changing the counting and digit arguments inside the proof, see [Note 00A](00a-refining-effective-abc.md). This page records the direct application.

## What supplies the proof of abc

**OpenAI proved the two results we use.** The [pinned source](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1) gives, for positive coprime $a+b=c$ and $R=\operatorname{rad}(abc)$,

1. [classical abc](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean#L46-L56) in the form $c<K_\epsilon R^{1+\epsilon}$ for each $\epsilon>0$ with one constant for all triples,
2. [an effective inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L24-L29) in the form $(1-\eta)\log c<\log R$ when $0<\eta<1/2$ and $\log c\ge T(\lceil64000/\eta\rceil)$.

Here $T(n)=2^{(2^{(2^n)^{50}})^3}$, with the [exact threshold in the Lean statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Statement.lean#L31-L48). All logs are natural. We use both proof implementations directly. The second input alone suffices for the explicit bounds below.

For the first input, [PrimeFactorABC](../lean/PrimeFactorABC.lean) checks pairwise coprimality including repeated entries such as $1,1,2$ and translates the prime product to Mathlib's radical. We then apply the LANA Project's [positive-to-signed implication](../lean/Iut/Abc/Classical.lean). [The first bridge](../upstream/OAIClassicalBridge.lean) proves both integer statements in their original definitions. The separate [IUT deduction](15-integer-abc-and-finite-exceptions.md#a-separate-conditional-deduction-through-iut) still has its premise. We neither assume nor establish the Corollary 3.12 variant.

## All square divisors, even when every prime moves

Put $x=29^b$, $A=169x^2$, $F=A+1$, $R=\operatorname{rad}(AF)$, with any integer $b\ge0$. If $h^2\mid F$, then $h\operatorname{rad}(F)\mid F$ by comparing prime multiplicities. Thus $hR\le377F$. With $h^4\ge x^3$ we obtain
$$
 x^3R^4\le377^4F^4,\qquad
 xR^4\le170\cdot377^4 F^3
$$
using $F\le170x^2$. Classical abc with exponent $4/3$ already bounds $x$. This argument needs no restriction on the cofactor, on $b$ modulo 256 or on the primality of $h$. [Transfer](../lean/BenchmarkTransfer.lean)

For the explicit result, $8\log R\le5\log F+3\log170+8\log377$. At $m=170667$, $\eta=64000/m$, the difference $8(1-\eta)-5$ equals $1/m$. If $\log F\ge T(m)$, the effective inequality would give $\log F<96m<2^{24}\le T(m)$. Hence **every hit satisfies** $6b\le\log F<T(170667)$. [Log calculation](../lean/BenchmarkHeight.lean) · [Bound](../lean/BenchmarkEffective.lean) · [Second bridge](../upstream/OAIHeightBridge.lean)

For any $F=DY^2$ we also have $R^2\le377^2 FD$. Above the stated height for any $0<\eta<1/2$, this yields $D>F^{1-2\eta}/377^2$. At $6b\ge T(170667)$ it gives $D^2>170^2 x$. No squarefreeness of $D$ is needed. [Lean proof](../lean/BenchmarkKernelEffective.lean)

## The quartic condition with equality included

Take $0<s<r$ odd and coprime with $3\nmid rs$. Write $r^4+s^4=Dz^2$ with $D$ squarefree and put $J=\operatorname{rad}(rs(r-s)(r+s))$, $W=J\sqrt D$. The [original equivalence](15-integer-abc-and-finite-exceptions.md) now gives finiteness at each positive loss. The following argument gives a cutoff even for weak inequalities.

Write $D=2d$ and $r^2+s^2=2v$. The prime 2 already occurs in $J$. Factoring $r^8-s^8$ gives
$$
 \operatorname{rad}\bigl(s^8(r^8-s^8)r^8\bigr)\le Jvzd\le r^4 W,
$$
since $v\le r^2$ and $4(zd)^2=(r^4+s^4)D\le4r^4D$. [Odd radical bound](../lean/WeightedOddRadical.lean)

For $\epsilon>0$ choose $m=\max(128001,\lceil512000/\epsilon\rceil)$. Then $8\eta\le\epsilon$ at $\eta=64000/m$. At $8\log r\ge T(m)$, the effective inequality on $s^8+(r^8-s^8)=r^8$ gives $r^{8-\epsilon}<r^4W$. Consequently $W\le r^{4-\epsilon}$ implies $r^8<3^{T(m)}$. [Effective region](../lean/WeightedEffective.lean)

## Decidability and actual computation

For rational $\epsilon=p/q>0$, the strict test is $(J^2D)^q r^{2p}<r^{8q}$. The [quartic search](../lean/WeightedSearch.lean) and [benchmark prime search](../lean/BenchmarkSearch.lean) have proved membership equivalences in [ABCChecked](../upstream/ABCChecked.lean). Their global ranges are enormous. We have not enumerated either full set. In particular, the finiteness theorem does not determine the existence of qualifying prime squares at [483](70-the-exact-squarefree-kernel-at-483.md) or [739](69-reciprocity-on-the-trace-words.md).

At $\epsilon=1/16$ and $r\le2000$, [PARI/GP](../scripts/weighted_endpoint.gp) and [Python](../scripts/weighted_endpoint.py) count 127 strict exceptions among 202,930 admissible pairs. The largest $r^{63}/(J^2D)^8$ in this box occurs at $(1331,113)$ with $(J,D,z)=(28765506,67538,6817)$. These are [arithmetic checks](../ARITHMETIC.txt). The kernel replay covers the inequalities, search specifications and [an explicit exception](../lean/WeightedExample.lean).

## Verification scope

The [4.32 catalog](../VERIFICATION.txt) checks the general implications with the two inputs as hypotheses. The [4.34.1 build](../upstream/VERIFICATION.txt) compiles the necessary OpenAI sources, the relevant catalog files and the two bridges together. The endpoint axiom reports contain only the standard Lean axioms. The verifier checks replay using the Lean kernel. No check of the program output substitutes for a proof of the global estimates.
