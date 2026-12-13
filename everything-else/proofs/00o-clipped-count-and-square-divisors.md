# Counting conditions and bounding moving square divisors

[Lean sources and verification](../upstream/advances/README.md) · [Clipped count](../papers/clipped-count.pdf) · [Square divisors](../papers/square-divisors.pdf) · [Witt carries](../papers/witt-carries.pdf)

## A smaller count for three directions

Let $a+b=c$ be a primitive positive sum. Set $H=\log c$ and $R=\log\operatorname{rad}(abc)$. In the coefficient count, a second degree constraint clips each strip of possible exponents. Counting the whole strip overestimates the cost of imposing simultaneous conditions.

[ABCHeight.Joint.improved](../upstream/advances/JointABC.lean#L95-L99) gives this inequality for an integer $s\ge 10^{10}$ and $H\ge\operatorname{cost}(s)$, with $L=\log s+2.7868$.

$$
(1-1.28/L)(H-R)<(2.56/L+58/s)H.
$$

The [integer threshold](../upstream/advances/JointUniform.lean#L55-L59) uses
$j=\max(38,\lceil3.988764/\eta-0.22655\rceil)$.
If $\eta>0$ and $H\ge T_j=2^{(2^{(2^j)^{50}})^3}$, then $(1-\eta)H<R$.
The [search](../upstream/advances/JointSearch.lean#L72-L85) keeps all ties for the optimal multiplier at a rational exponent.

The Lean proof uses finite sums and gives the coefficient $2.56$. The [paper](../papers/clipped-count.pdf) also gets $2.544$ with a separate integral estimate. Its [integer calculation](../upstream/advances/checks/clipped_surplus.py) encloses the limiting integral. The transition to the limit is a written argument.

## The cofactor may vary

Set $F=1+169\cdot29^{2n}$, $H=\log F$, $Y=(\log\log H/(145\cdot10^{30}))^{1/54}$ and $Q(z)=z/\log z$. Suppose $H\ge\exp(\exp(145\cdot10^{30}(10^{16})^{54}))$. Every $d$ with $d^2\mid F$ satisfies

$$
\log d < 156.273\, Q(1+\log Y)\,\frac{H}{Y}.
$$

[QuadInversion](../upstream/advances/QuadInversion.lean#L67-L78) gives this bound and the corresponding constant $312.546$ for a powerful divisor. The argument allows every prime in $d$ and $F/d^2$ to change with $n$. In particular $\log d=o(H)$. The threshold leaves small indices undecided.

[QuadEndpoint](../upstream/advances/QuadEndpoint.lean#L20-L28) treats any side of a primitive triple. It charges repeated factors and factors of multiplicity at least three separately. See [Paper 00P](../papers/square-divisors.pdf) for the calculation and [the finite checks](../upstream/advances/checks/quad_check.py) for small models.

## A separate fact about Witt carries

Over $\mathbb F_p$ for an odd prime $p$, the two carry operators at distinct nonzero parameters $a,b$ have a commutator of rank $p-1$. Its kernel is spanned by $L_p(X/a)L_p(X/b)$, where

$$
L_p(T)=\sum_{j=0}^{(p-1)/2}\binom{(p-1)/2}{j}^2 T^j.
$$

Lean checks the [rank](../upstream/advances/CarryRank.lean#L133) and the [kernel](../upstream/advances/CarryLegendre.lean). The equivalence between vanishing at both parameters and supersingularity of the Legendre curve with parameter $a/b$ uses [Deuring’s criterion as stated by Finotti, (1.2)–(1.3)](https://www.impan.pl/shop/publication/transaction/download/product/83332#page=1). The criterion and the generalizations in [Paper 00Q](../papers/witt-carries.pdf) are outside this Lean check.
