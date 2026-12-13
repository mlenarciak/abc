# 00L. Quality records and transcendental exponents

[Paper](../papers/quality-records-and-transcendental-exponents.pdf) · [LaTeX](../papers/quality-records-and-transcendental-exponents.tex) · [Lean guide](../upstream/switches/README.md)

Consider primitive positive triples $a+b=c$. Write $P=\operatorname{rad}(abc)$. We may fix an exponent $s>1$ and optimize the multiplier $K(s)=\sup c/P^s$, or fix a positive integer $m$ and optimize the exponent

$$
s_m=\sup\frac{\log(c/m)}{\log P}.
$$

Paper 00I writes the first function in the variable $\delta=s-1$. The numerical pair $(P,c)$ can have more than one realization. For instance $1+12=4+9=13$ gives the same pair $(78,13)$.

## The record

* The largest quality $s_1$ exists and is transcendental. The height bound follows from the [direct proof](00g-from-local-savings-to-integer-abc.md) applied above an explicit witness. Irrationality follows from prime valuations. Gelfond–Schneider excludes every remaining algebraic value.
* More generally, each $s_m$ is attained and transcendental. The paper proves $s_m>1+1/(10m)$ and strict decrease to one.
* Uniqueness of the pair attaining $s_m$ uses the [four exponentials theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/FourExponentials.lean#L30-L35). If two distinct positive squarefree radicals gave the same irrational exponent with algebraic scores, their two logarithms would be rationally independent, as would one and the exponent. All four exponentials would be algebraic. This also shows that equality of ordinary qualities forces equality of numerical pairs.

## Changes of winner

The winning pairs change infinitely often as $s$ decreases to one. Any interval bounded away from one contains only finitely many changes. At each change with $1<s<2$ the exponent is transcendental. With four exponentials there are exactly two winning pairs and the multiplier there is also transcendental. The paper extends the argument to all nonintegral exponents above one and exhibits a distinct phenomenon at integer exponents.

## What the smaller verification covers

The [654-module check](../upstream/switches/ABCChanges.lean) proves attainment and transcendence for $m=1$, the accumulation of changes and the switch statements on $1<s<2$. It includes the proof of Gelfond–Schneider. The deductions using four exponentials have that statement as a named hypothesis. Each of those theorems takes the premise as an explicit argument. The proof of four exponentials is external to this graph. The additional results on arbitrary $m$ and the algorithms in the paper require the distinctions in the [verification guide](../upstream/switches/README.md).
