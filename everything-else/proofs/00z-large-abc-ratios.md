# Large ratios of height to radical

[All papers](../papers/README.md) · [Integer abc](../../README.md)

For positive primitive triples $a+b=c$, write $P=\operatorname{rad}(abc)$ and $E=\log(c/P)$. These three papers construct examples with **large** $E$. The upper bound in the main integer abc proof is a separate argument.

| Paper | Result | Reproduction |
| --- | --- | --- |
| [Spectral projections for packing cross-polytopes](../papers/spectral-packing.pdf) | The coefficient 6.85885 works infinitely often in $E>6.85885 \sqrt{\log c}/\log\log c$. | [Two exact arithmetic checks](../scripts/spectral-packing/README.md) |
| [Counting exceptional abc triples](../papers/counting-exceptional-abc.pdf) | Many triples exist under a common height cap, including families with prescribed divisors of $a$. | [Finite checks](../scripts/counting-exceptional-abc/README.md) |
| [Airy functions and exceptional abc triples](../papers/airy-endpoint.pdf) | A bound in each dimension reaches the endpoint of the matrix estimate. It also gives counts of distinct heights. | [Examples and series checks](../scripts/airy-endpoint/README.md) |

These are written proofs. The first uses two computer-assisted inequalities. The others include finite checks of examples and intermediate calculations. A [separate Lean proof](../upstream/packing/README.md) verifies the coefficient 6.78891681, using a quartic version of the argument of [Paper 00M](00m-packing-and-extreme-abc-triples.md).

## From a packing bound to many examples

Let $\Delta_n$ be the supremal upper density for translative packings of the unit ball of $\ell_1^n$. If $\limsup \Delta_n^{1/n}\le 2/A$, the lattice construction of [Bright, Sections 2.4 and 3](https://arxiv.org/pdf/2301.11056#page=5) connects the density to a large ratio $c/P$. The counting argument replaces a shortest vector by a whole set of lattice points. For fixed $0<C<4\sqrt A$ and $B=\sqrt X/\log X$ it gives at least

$$
\exp((4\sqrt A-C-o(1))B)
$$

primitive triples with $\log c\le X$ and $E\ge CB$. Their even summands can be chosen multiplicatively independent. The spectral paper permits $A=\exp(1.07849108)$.

One example with prescribed divisibility is particularly concrete. For every sufficiently large integer $N$, at least $e^{N/2}$ triples have $N!\mid a$, $E\ge N/2$ and $\log c\le(1/A+o(1))(N\log N)^2$. Every prime factor of $bc$ lies between $N$ and $(1+o(1))N\log N$, with a strict lower endpoint. This prescribes divisibility of $a$. Its exact valuations may be larger.

The Airy paper passes from triples to distinct values of $c$. The last row of its example table proves the existence of more than $\exp(4000)$ distinct heights with $\log c\le10^{13}$ and $E\ge730000$. The [finite calculation](../scripts/airy-endpoint/finite.py) verifies the inequalities used to prove existence without enumerating the triples.

## What the two spectral certificates delimit

The 64-row trial gives a lower bound for the matrix path gain $\Gamma_*$. The 96-mode multiplier gives an upper bound by estimating the full frequency continuum. The two together give

$$
0.07849108<\Gamma_*<0.0787072,\qquad
6.85885<4\exp((1+\Gamma_*)/2)<6.8596 .
$$

The upper comparison limits this formula. It places no upper bound on the best coefficient for exceptional triples. The trial is sufficient for the arithmetic lower bound.

*stay kind, stay humble, stay curious. its a brave new world.*
