# Interior digits of large power divisors

[Paper 51](../papers/interior-digits-of-divisors.pdf) · [TeX](../papers/interior-digits-of-divisors.tex) · [InteriorDigits](../lean/InteriorDigits.lean) · [InteriorResidue](../lean/InteriorResidue.lean) · [InteriorWindows](../lean/InteriorWindows.lean) · [InteriorEndpoint](../lean/InteriorEndpoint.lean) · [interior_residue.py](../scripts/interior_residue.py) · [interior_endpoint.py](../scripts/interior_endpoint.py)

## A uniform digit bound

Let $p^2\mid 1+169\cdot29^{2n}$, where $p$ is any positive integer at least $29^{3n/4}$. For every fixed $\varepsilon>0$, uniformly over these $p$ and positions within their ordinary or balanced base-29 expansions, we have the following conclusions as $n\to\infty$.

- All blocks of a given length of at least $(3/16+\varepsilon)n$ digits occur at most once in the same expansion, even if they overlap. No such block is all zeros.
- The number of nonzero digits in every block of length at least $(1/6+\sqrt2/10+\varepsilon)n$ tends to infinity.

These are restrictions on a large square divisor if one exists. They give no bound on the number of such $n$.

## Moving coefficients and higher powers

Fix integers $q,h\ge2$. Suppose
$$
 A_nq^{hn}+B_n=mp^h,\qquad
 A_n,m,p>0,\quad B_n\ne0,\quad \log(A_n+|B_n|)=o(n)
$$
with integral entries and $\log_q p/n\to s\in(0,1]$. Put $\beta=s(1-s)$. A sparse integer is a bounded sum of powers $q^j$, with $0\le j=O(n)$, multiplied by rational coefficients of logarithmic height $o(n)$. For $0<l\le t$, $l/n\to L$, $t/n\to T\le s$, suppose that some quotient $z$ of sparse integers satisfies
$$
             \|p q^{-t}-z\|\le q^{-l+o(n)}
$$
where the norm is distance to the nearest integer. Then $L\le2\beta$, with the further bound
$$
       L\le 1/6+\sqrt2/10=0.308088\ldots\qquad (s\ge3/4).
$$
For finitely many disjoint intervals satisfying the approximation hypotheses one has $\sum_i(L_i-\beta)_+\le\beta$. In particular when $s=1$ every positive limiting interval length is excluded.

## How the proof works

Sections 2–4 derive a determinant estimate for rational sequences from the [Subspace Theorem, Bilu, Theorem 2.5](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=7). This gives a lower bound for the distance of $pA/B$ to an integer, for sparse integers $A,B$, and yields both the block repetition test and the simultaneous estimate.

Sections 5–7 keep the pieces on both sides of the interval. A translated triangle of monomials forces them onto a curve. Its top homogeneous part must have high order along the original binomial. Taking a product over the roots of the binomial handles a reducible binomial in the Laurent ring.

Section 8 calculates the allowable order. An exact computation checks 382 rational matrices. One exceptional support limits this comparison at the displayed constant. Its polynomial is
$$
 U^2 V^6-27UV^6+90UV^5-105UV^4+40UV^3+6V-5 .
$$
This proves sharpness for the stated comparison of supports. The optimal arithmetic bound remains open.

Lean verifies the finite row estimate for every exponent, the Sylvester permutation bound, the main scalar comparisons and the exceptional support inequality. The Python scripts perform the finite rank computation and separate checks on sample residues. The Diophantine proof is written and ineffective.
