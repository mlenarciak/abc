# Counting large triples by local deformation

For $U>1$ set $\Lambda=\sqrt{U\log U}$. Let $A(U,T)$ be the set of positive ordered triples with
$$
     a+b=c,\quad \gcd(a,b)=1,\quad \log\operatorname{rad}(abc)\le U,
                        \quad \log\log c\ge T .
$$

**Theorem 1 of the [paper](../papers/counting-triples-by-local-deformation.pdf) ([source](../papers/counting-triples-by-local-deformation.tex)).** For a sufficiently large absolute $C$, as $U\to\infty$,
$$
      \log(2+\#A(U,C\Lambda))\ll U^{3/4}(\log U)^{1/4}.
$$

This replaces the exponent $5/6$ in [Paper 31](127-variable-exponent-triples.md) with $3/4$ at the same scale of cutoff. It bounds the number of triples with very large height. It leaves the largest individual height open.

## Why the exponent changes

Fix $K$ from [Paper 29, Theorem 2](../papers/counting-large-triples.pdf) and separate primes whose exponent is at least $\exp(K\Lambda)$. If there are $k>(U/\log U)^{1/4}$, one such prime is at most $\exp(U/k)$ and the fixed-prime estimate suffices. For smaller $k$, put $d=2k$ and $L=U\exp(K\Lambda)$. The coordinates $x$ consist of the selected primes and their exponents. The three remaining factors have logarithms at most $L$.

* Section 2 gives two integral equations for the two ratios of the remaining factors. Their Jacobian with respect to the ratios is invertible. This lets us keep the cost of $\log L$ linear in $d$ in the count.
* Sections 3 and 4 use one auxiliary prime throughout the remaining descent. The estimate in Lemma 4 depends linearly on the allowed loss $A$ in valuation, even on a chart with a Jacobian divisible by the prime. The proof moves each point along a tangent field to a nearby algebraic hypersurface and reduces all monomials in the displacement variable.
* Section 5 uses [Lazarsfeld, Theorems 2.11, 3.2 and 3.3](https://arxiv.org/pdf/0901.0651#page=15) to get a polynomial with nonzero restricted differential. A rank comparison then produces small integral equations. The descent costs $O(d\log L+d^3\log U+\log U+U/\Lambda)$ in the logarithm of the count, as required at $d\le 2(U/\log U)^{1/4}$.

The complete argument is a written proof for independent review. It uses [Pasten, Theorem 2.1(ii)](https://arxiv.org/pdf/2312.03566#page=3) for the residual derivative and [Krick, Pardo and Sombra, Theorem 1 and Corollary 2.10](https://arxiv.org/pdf/math/9911094) for certificates and heights.

## Verification

[Lean](../lean/CenteredDeformation.lean) checks a choice of separated slopes, the bound for the numerator degree and the linear algebra behind the rank decrease. [Python](../scripts/centered_deformation.py) checks 900 slope examples, 2,388 degree and rounding tests and three exact computations on a chart with nonunit Jacobian at precisions 25,600, 204,800 and 691,200. The flow, multiplier ideals and height estimates are outside the Lean verification.
