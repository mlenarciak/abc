# The exact leading coefficient for a fixed set of sites

[Paper 00N](../papers/sharp-width-in-placewise-approximation.pdf) · [TeX](../papers/sharp-width-in-placewise-approximation.tex) · [Lean theorem](../upstream/width/CollectWidth.lean) · [Reproduce](../upstream/width/README.md)

Suppose a tensor has good approximations at the different places of a number field. Each place can use a different approximation. How much does that freedom cost in the global comparison?

Use the entrywise bounds in [OpenAI’s placewise theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/HeightPrice/Spec.lean#L22-L36). Write $w$ for half the perimeter of the convex hull of $k+1$ labeled sites, $k\ge 1$, and $0<\zeta\le1$ for the saving fraction. The [Lean result](../upstream/width/CollectWidth.lean) gives one functional, valid across layouts, for which the least uniform additive loss $L$ satisfies

$$
w\log\left(1+\left\lfloor\frac{20}{k\zeta}\right\rfloor\right)
\le L \le w\log\left(\frac{64+2\zeta}{\zeta}\right).
$$

For fixed sites this pins down the leading coefficient of $\log(1/\zeta)$ as $w$. At two sites one unit apart with $\zeta=1/100$, the lower bound is $\log(2001)$ and the upper bound is $\log(6402)$. The earlier allowance is $60\,000$.

## How the bounds meet

* For the upper bound, [group words by multiplicity](../upstream/width/PriceCollect.lean) before charging the error. The [entropy estimate](../upstream/width/CollectEntropy.lean) gives the dependence on the saving fraction.
* For the lower bound, [restrict to equal sums of squares](../upstream/advances/EqualEnergy.lean). A shared coordinate then forces the surviving words to be equal. [The integral construction](../upstream/advances/SharedProduct.lean) realizes this obstruction over every number field.
* The [finite congruence comparison](../upstream/width/FiniteTransfer.lean) is also checked in Lean. The variant with a different price at every place is a written extension.

This answers a question about a comparison used inside the proof. Turning the smaller loss into a better height bound for integer abc requires checking the rest of the parameter choices.
