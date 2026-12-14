# 00L. Quality records and transcendental exponents

[Paper](../papers/quality-records-and-transcendental-exponents.pdf) · [LaTeX](../papers/quality-records-and-transcendental-exponents.tex) · [Lean guide](../upstream/records/README.md)

Consider primitive positive triples $a+b=c$. Write $P=\operatorname{rad}(abc)$. We may fix an exponent $s>1$ and optimize the multiplier $K(s)=\sup c/P^s$, or fix a positive integer $m$ and optimize the exponent

$$
s_m=\sup\frac{\log(c/m)}{\log P}.
$$

Paper 00I writes the first function in the variable $\delta=s-1$. The numerical pair $(P,c)$ can have more than one realization. For instance $1+12=4+9=13$ gives the same pair $(78,13)$.

## The record

* The largest quality $s_1$ exists and is transcendental. The height bound follows from the [direct proof](00g-from-local-savings-to-integer-abc.md) applied above an explicit witness. Irrationality follows from prime valuations. Gelfond–Schneider excludes every remaining algebraic value.
* More generally, each $s_m$ is attained and transcendental. The sequence decreases strictly to one.
* Uniqueness of the pair attaining $s_m$ uses the [four exponentials theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/FourExponentials.lean#L30-L35). If two distinct positive squarefree radicals gave the same irrational exponent with algebraic scores, their two logarithms would be rationally independent, as would one and the exponent. All four exponentials would be algebraic. This also shows that equality of ordinary qualities forces equality of numerical pairs.

## A smaller finite list

Bonse’s [2011 example](https://arxiv.org/pdf/1409.2974#page=22) has $b$ even. For any power of two $t$, the triple $(a^t,c^t-a^t,c^t)$ is primitive, and $c^t-a^t=bth$ with integral $h$. Its radical is at most $Ph$. The new height divided by the new radical exceeds $bt/P$.

Choosing $t$ in a dyadic interval depending on $m$ gives $s_m>1+g(m)$, where $g(1)=1/3$, $g(m)=1/4$ for $2\le m\le1024$, and otherwise

$
g(m)=\frac{735000000}{\max(m,108780000000)}.
$

At $m=10^{12}$ the threshold index falls from $41\,549\,687\,944\,535$ to $5657$ using the [same cutoff formula](00i-optimal-multiplier.md), then to $1412$ using [filiform masks](00t-smaller-integer-abc-cutoffs.md). The [arithmetic check](../upstream/records/dyadic.py) uses rational intervals. Neither cutoff is within practical reach.

## Changes of winner

The winning pairs change infinitely often as $s$ decreases to one. Any interval bounded away from one contains only finitely many changes. At each change with $1<s<2$ the exponent is transcendental. With four exponentials there are exactly two winning pairs and the multiplier there is also transcendental. The [general tie theorem](../upstream/records/AllTies.lean) covers every nonintegral exponent above one, even for triples that do not attain the maximum. The examples at integer exponents are written proofs.

## Verification

The [combined Lean proof](../upstream/records/complete/ABCRecordsFull.lean) supplies four exponentials from OpenAI's formalization. Its [six axiom reports](../upstream/records/complete/VERIFICATION.txt) list only Lean's standard axioms. The [verification guide](../upstream/records/complete/README.md) explains the seven source adaptations and two import changes.

The [659-module proof](../upstream/records/README.md) includes the general tie result, the explicit dyadic improvement and the limit. The earlier [654-module deduction](../upstream/switches/README.md) treats the quality record and switches in $1<s<2$. Both include Gelfond–Schneider and take four exponentials as an explicit argument for the results that use it.
