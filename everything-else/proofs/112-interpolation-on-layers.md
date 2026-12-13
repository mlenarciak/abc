# Interpolation on layers and small ideals in cubic fields

The [nine-page paper](../papers/interpolation-on-layers.pdf) and [TeX source](../papers/interpolation-on-layers.tex) give a written argument for independent review. It builds on the cubic trace reduction in [Note 110](110-cubic-traces-and-conductors.md). The [four-ideal calculation](111-four-ideals.md) is a separate finite example. The bound here uses no computed matrix rank.

## 1. Conductor bound

For an elliptic curve over $\mathbf Q$ with conductor $N$ let $H=\log\max(2,|c_4|,|c_6|,|\Delta_E|)$ in a global minimal equation. Theorem 1 gives
$$
  H\ll_\epsilon N^{\alpha_*+\epsilon},\qquad
  \alpha_*=\frac12+\frac{1/3+1/(8\sqrt e)}{1+2\sqrt e}
                =0.5952077105\ldots
$$
for each fixed $\epsilon>0$. This estimate uses Burgess's character bound. With the Riemann hypothesis for real primitive Dirichlet characters as an explicit input the exponent is $1/2$. That input enters at a single step in §5.1, through the prime estimate of [Paper 14, Corollary 7](../papers/cubic-traces-and-conductors.pdf). See [Lamzouri, Li and Soundararajan, Lemmas 2.2–2.3](https://arxiv.org/pdf/1309.3595#page=5) and the separate [Dirichlet GRH verification record](https://math.mit.edu/~drew/grh/).

The bounds still allow the absolute discriminant to grow faster than every power of the conductor. Neither the integer abc conjecture nor the Mordell benchmark follows.

## 2. One value per point of a layer

Fix $m,A,\eta$ and choose $P>(A+1)\lceil2/\eta^2\rceil$. For all sufficiently large multiples $r$ of $P$, set $g_i=i\bmod P$ for $0\le i<r$. Consider the layer
$$
   T_s=\{t\in\{0,\dots,m-1\}^r:\sum_i t_i=s\},\qquad s\le r(m-1)/2.
$$
Let $f_a$ be polynomials on the layer of degrees at most $s-\eta rm$. For any integer $c$, Theorem 2 says that
$$
   \sum_{a=0}^A f_a(t)
      \left\{\frac{c+\sum_i g_i t_i}{P}\right\}^{a}=0
      \qquad(t\in T_s)
$$
implies that every $f_a$ vanishes on $T_s$. Braces denote fractional part, and the term of order zero has multiplier one.

To see why there is enough information, identify functions on the layer with a homogeneous part of $\mathbf C[Z_0,\ldots,Z_{r-1}]/(Z_i^m)$. Multiplication by $\sum_i Z_i$ and its adjoint give a positive operator whose spectrum on the low-degree functions lies above a fixed threshold. Rotate it by the $P$ characters of the phase $\sum_i g_i t_i$. The rotated operators have sum at most the identity, and their commutators tend to zero in norm.

Continuous cutoffs decompose a putative relation into finitely many parts. In each part at most $2/\eta^2$ frequencies can contribute in the limit. The problem then reduces to uniqueness for a sum of exponentials times polynomials at consecutive integers. The number of available values exceeds the number of coefficients.

## 3. Where the half comes from

Section 3 lifts this interpolation to a growing grid by a binomial coefficient identity modulo an auxiliary prime. It also gives an upper limit for the same interpolation problem. On a layer of total $n$ and sum of coordinate caps $T$, every function has polynomial degree at most $\min(n,T-n)$. Use products of binomial coefficients for point indicators, reflecting the coordinates if necessary. The product of the linear factors for the tested values in each fiber therefore gives a polynomial vanishing at all tested points of weight at most $T/2+o(T)$ when the fiber length times the weight of the first variable is $o(T)$.

The growing grid approaches this limit. In the determinant of §4 the sum of all exponents of the approximating elements is constant. The common contribution then cancels by the product formula. Each individual error is charged only up to the cap of its coordinate. A large family with a common residue must incur a cost of at least one half of the normalized log norm of the modulus per direction in the uniform bound of Proposition 4. The argument adapts [Pasten's determinant, §§2–4](https://arxiv.org/pdf/2612.02284#page=2).

At the prime $p$ from [Note 110](110-cubic-traces-and-conductors.md), primitive ideal factors of norm up to $p^\delta$ are consequently usable for every fixed $\delta<1/2$. This suffices for the real-character estimate. For the Burgess estimate, the difficult range has cubic field discriminant $D$ with $\log D/\log p$ tending to a limit at least $2\sqrt e$. Section 5.3 passes to a quadratic extension in which the ratios
$$
                   \frac{x+y\sqrt\ell}{x-y\sqrt\ell}
$$
supply distinct corrections at one residue-degree-two prime or at a pair of split primes. The count of coprime pairs, the reduction in the local budget after extension and the least nonresidue estimate give the exponent above.

## 4. Checkable parts

* [TraceLayerOperators](../lean/TraceLayerOperators.lean) checks the single-coordinate commutator, the eigenvalue shift from raising a vector between layers assuming the commutator relation, and the spectral gap inequality.
* [TracePhaseIndependence](../lean/TracePhaseIndependence.lean) proves uniqueness for exponential polynomials over any field of characteristic zero, allowing different degrees and zero summands.
* [TraceCollectiveBounds](../lean/TraceCollectiveBounds.lean) checks the finite comparisons including $0.595<\alpha_*<0.596$.
* [The layer replay](../scripts/trace_layers.py) checks commutator and Fourier identities, 2,640 phase systems, five digit decompositions and a lifted rank of 273. A small negative control gives rank 84 instead of 90 for one shift. The largeness hypothesis on $r$ matters.
* [The quadratic replay](../scripts/trace_quadratic.py) checks residue injections at 29 primes in both splitting cases and 10,000 exact inequalities for forming products of small primes.

The analytic localization, the passage from one layer to a growing grid, the number field argument and the character estimates remain written mathematics.
