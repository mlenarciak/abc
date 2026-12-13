# Polynomial bounds for fractional parts of powers

[Paper 52](../papers/polynomials-at-fractional-powers.pdf) · [TeX](../papers/polynomials-at-fractional-powers.tex) · [ShiftedCoefficients](../lean/ShiftedCoefficients.lean) · [shifted_powers.py](../scripts/shifted_powers.py)

## A nonlinear estimate

Take distinct real algebraic $\alpha_i>1$, none an algebraic integer.
For arbitrary integers $x_i$ with $\log(1+|\alpha_i^n-x_i|)=o(n)$
write $y_i=\alpha_i^n-x_i$. For any nonzero fixed polynomial $P$
with algebraic coefficients, its value at $\mathbf y$ is eventually
nonzero and
$$
  \log|P(\mathbf y)|=o(n).
$$
For example, the distance in polynomial value from the circle
$y^2+z^2=1$ for the individual fractional parts of $(3/2)^n$
and $(9/4)^n$ is greater than $\exp(-\epsilon n)$ eventually for
every $\epsilon>0$. Multiplicative dependence of the bases is allowed.

Theorem 1 permits bounded-degree polynomials with moving coefficients.
Each coefficient may be a quotient of bounded sums of terms of logarithmic
height $O(n)$ whose total absolute logarithmic size outside a fixed
finite set of places is $o(n)$, in a fixed number field. Normalize
the polynomial value by the largest coefficient in absolute value.

## When traces intervene

Theorem 2 gives the exceptions for arbitrary real algebraic bases
greater than one. In a finite Galois field containing the data let
$M$ count its roots of unity and fix $n\bmod M=r$. Group the
bases by conjugacy of $\gamma_i=\alpha_i^M$. In each group where

1. $\gamma_i$ is integral,
2. all its conjugates of absolute value greater than one occur among the $\gamma_j$, and
3. $\alpha_i^r\in\mathbf Q(\gamma_i)$,

eliminate one error by the signed trace identity in Section 1.
Apply the estimate to the **reduced** coefficients, with exact
vanishing when the reduced polynomial is zero. For floors and a
fixed polynomial this gives finitely many possible exponential
rates. It does not decide which patterns recur.

The proof translates the same finite polynomial space separately
at each place, retaining a common set of multipliers of a putative
relation. The Subspace Theorem bounds the sum of the weights after
deleting the leading terms of these multiples. A derivative then
produces a linear relation whose terms have to match under Galois
conjugation. See [Corvaja and Zannier, Theorem 1](https://arxiv.org/pdf/math/0403522#page=1)
for one power near an integer and [Kulkarni, Mavraki and Nguyen, Theorem 1.4](https://arxiv.org/pdf/1511.08525#page=3)
for linear combinations of powers.

## Scope

Lean checks the descent from bounded translated coefficients to a
nonconstant affine witness over a characteristic-zero domain.
The script checks 1,900 pivots of translated relations and four
trace examples through $n=150$. The local basis estimate and
the number-theoretic conclusions are written proofs. The bounds
are ineffective and give neither equidistribution nor abc.
