# Weighted jets and simultaneous orders of rational power products

The [paper](../papers/weighted-jets-and-orders.pdf) and [TeX source](../papers/weighted-jets-and-orders.tex) give a written proof for independent review. This strengthens the estimate in [Note 124](124-simultaneous-order-product.md).

## The order bound

Let $Q\ge2$ be an integer and $P=\log Q$. Let $\alpha_1,\ldots,\alpha_k$ be multiplicatively independent nonzero rationals that are units at $Q$. Write $h_j=\log\max(|u_j|,|v_j|)$ for $\alpha_j=u_j/v_j$ in lowest terms, and $g$ for the order of the subgroup they generate modulo $Q$. Suppose $1\le s\le k$ linearly independent integer vectors $b_i$ satisfy
$$
      \alpha^{b_i}\equiv1\bmod Q^{A_i},\qquad A_i\ge1.
$$
Define $B=\max_{i,j}|b_{ij}|$, $J=\log(\mathrm e k 2^{k+6}(kB)^k(P+1))$, $m=16+\lceil1024 kJ/P\rceil$. Theorem 1 gives
$$
  \prod_{i=1}^s A_i\le 2g\min(m,2^{25}k^2)(2m)^s
               \left(\frac{2^{16}k^2}{P}\right)^k\prod_{j=1}^k h_j .
$$

At fixed $k$ a single power product now costs $O_k(1+(\log B)/P)$ in the coefficients. For all $s$ the residue subgroup still enters once, and the factor inside the $k$th power uses $k^2$ in place of $k^3$. The dependence on $g$ still allows a cost of order $p$ when $Q=p$ is a prime. This leaves an obstruction to controlling individual large moving primes in $abc$ triples.

## Where the savings come from

1. **Theorem 2** realizes prescribed Taylor coefficients along a progression in a torus, with a choice of including one additive coordinate. The hypothesis uses volumes of rational quotient polytopes. It accounts for the different weights on the derivatives. Compare [Fischler and Nakamaye, Proposition 3.2](https://arxiv.org/pdf/1209.2354#page=8) for ordinary multiplicities.
2. **Section 2.2** takes a product of curves. A progression has few product points. Counting conditions there gives a lower bound on vanishing, while selecting one Taylor coefficient at a time gives an upper bound from the pole divisor on a curve. This supplies the estimate used on the blowup in Section 2.3.
3. **Section 4** uses polynomials in the additive coordinate motivated by [Yu, equation (4.22)](https://doi.org/10.1007/s11511-013-0106-x). At each good prime a triangular change of rows combines the additive derivatives with a single linear form. The rank estimate (7) groups terms by their **total** degree in that coordinate. The two degree ranges add.

## Checks and limits

[CharacterJetInterpolation.lean](../lean/CharacterJetInterpolation.lean) covers the branch inequalities and leading exponents. [LinearCoefficientBound.lean](../lean/LinearCoefficientBound.lean) checks the triangular determinant change, a rank bound from a grouped expansion, and numerical comparisons. The geometric and analytic arguments remain written proofs.

[Character tests](../scripts/character_jet_interpolation.py) check 90 full modular ranks, 2,520 local powers and 6,000 size bounds. [Additive tests](../scripts/linear_coefficient_bound.py) check 5,420 integral derivatives, 36 full modular ranks, 5,120 row and truncation identities and 810 numerical comparisons.
