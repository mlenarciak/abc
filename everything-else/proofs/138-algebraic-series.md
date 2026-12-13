# Rational values of algebraic series on two scales

[Paper 42](../papers/algebraic-series.pdf) · [TeX](../papers/algebraic-series.tex) · [Lean lemmas](../lean/SeparatedAlgebraicSeries.lean) · [Exact checks](../scripts/separated_algebraic_series.py)

Fix an integer $q\ge2$ and let $\Phi(T,X)$ be a convergent algebraic power series at zero with rational coefficients. If $\Phi(q^{-n},q^{-m})$ is rational along a sequence with $m\to\infty$ and $m=o(n)$, then $\Phi$ is a rational function. If the denominators divide $d q^{an}$ for fixed integers $a\ge0$, $d\ge1$, the series is a polynomial in $T$ of degree at most $a$ over $\mathbf Q(X)$.

For a nonrational series the rational-value pairs with both indices sufficiently large form exactly a finite union of rational affine lines restricted to that grid. The union can be empty. This description uses [Corvaja and Zannier, Theorem 1, p. 78](https://www.numdam.org/item/10.1016/j.ansens.2004.09.003.pdf#page=3) for comparable indices. Their condition (2) fails for the separated indices in our first statement. To check their projective height condition (4) near the diagonal, we replace $m$ by an index $b$ with $m=eb+r$, $e\in\{1,2\}$, chosen so that $|n-b|\gg n$.

## How to get an identity

At the separated scales one multiplier of degree $L=\lfloor n/(10m)\rfloor$ makes gaps in the series coefficients of several algebraic functions at once. The positions of the gaps differ by about $n/m$. After clearing powers of $q$, a rational error is too small to be nonzero. The same holds for a positive multiple of $L$ divided derivatives. A nonzero minor in the differential span can vanish at the evaluation point, but only to order $O(L/m)$. Differentiating a cleared identity that many times recovers the missing direction. No nonsingularity of the evaluated minor is assumed.

## Two terms in a polynomial value

Let $P\in\mathbf Q[Y]$ have degree $k\ge2$ and every real zero rational and simple. Take $a,b\in\mathbf Q^\times$. Up to interchanging terms, all but finitely many solutions of

$$
 P(y)=a q^{-n}+b q^{-m},\qquad y\in\mathbf Q,\quad n,m\ge1
$$

belong to three families.

* The terms cancel and $P(y)=0$.
* For a rational root $z$, one has $P(z+W)=cW+eW^k$, with $ce\ne0$, $q^{m-kn}=bc^k/(ea^k)$ and $y=z+(a/c)q^{-n}$.
* For a fixed $n$, one has $P(Y)-a q^{-n}=e(Y-z)^k$ with $e,z\in\mathbf Q$ and $e\ne0$. Take $y=z+w$ with $w^k=b q^{-m}/e$.

For example, $y^3-y=q^{-n}+q^{-m}$ has only finitely many rational solutions with positive integer indices. Changing one sign gives the infinite family $y=q^{-n}$ for $y^3-y=q^{-3n}-q^{-n}$. The theorem does not compute the finite exceptions. Fixed indices with more than one distinct root in the shifted polynomial use [Evertse, Schlickewei and Schmidt, Theorem 1.1, p. 808](https://arxiv.org/pdf/math/0409604#page=2).

## Scope

Proposition 5 gives two necessary field conditions when the Taylor coefficients are allowed to be algebraic in a fixed number field. The rational-coefficient theorem by itself does not control an unrestricted moving cofactor in the benchmark equation.

The Lean development covers the specialization identity under its product-rule and minor hypotheses, two clearing bounds, critical-value separation and the substitution in the second family. The analytic and finiteness arguments are written proofs. The script checks nine Taylor and specialization examples, 4,756 nonzero critical points in finite fields with coprime exponents, 486 collisions with the coprimality condition removed and 1,800 substitutions.
