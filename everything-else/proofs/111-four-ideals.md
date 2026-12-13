# Four small ideals and the conductor of an elliptic curve

The [eight-page paper](../papers/four-ideals.pdf) and [TeX source](../papers/four-ideals.tex) sharpen two exponents in [Note 110](110-cubic-traces-and-conductors.md). Both papers are drafts for mathematical review.

For an elliptic curve over $\mathbf Q$ with conductor $N$ let $H=\log\max(2,|c_4|,|c_6|,|\Delta_E|)$ using a minimal integral equation. The bounds have the form $H\ll_\epsilon N^{\alpha+\epsilon}$ for each fixed $\epsilon>0$.

| Input beyond the elementary determinant | Two ideals in Note 110 | Four ideals here |
| --- | --- | --- |
| Burgess's character-sum bound | $1/2+1/(2+2\sqrt e)$ | $1/2+7/(14+16\sqrt e)=0.673355\ldots$ |
| The Riemann hypothesis for real primitive Dirichlet characters | $9/14$ | $5/8$ |

The real-character input is explicit. It is used only to count small degree-one prime ideals, as in [Paper 14, Corollary 7](../papers/cubic-traces-and-conductors.pdf). The external [Dirichlet GRH project](https://math.mit.edu/~drew/grh/) has its own verification record. Our Lean checks below concern the finite numerical comparisons. Both exponents still permit superpolynomial growth in the absolute discriminant.

## 1. How large the small ideals can be

Use the primitive cubic trace of Note 110 with cubic discriminant $D$, logarithmic size $W$ and moving prime $p$. In the only range needing improvement, the valuation $B$ of the high image satisfies $B\log p=(3+o(1))W$. The other two images are units. Their negative ratio $z$ satisfies $h(z)\le W$ and $z\equiv1\bmod\mathfrak Q^B$, where $\mathfrak Q$ has norm $p^2$.

Match interpolation indices together with primitive ideals of norm at most $p^\delta$. If the count is at least $p^{\theta-o(1)}$ and $\delta<2/7$, Proposition 4 gives
$$
           \log W\le\tfrac12\log D+(1-\theta)\log p+o(\log p).
$$
The proposition allows a fixed loss in $\theta$ which tends to zero as $\delta$ approaches $2/7$.

The source of $2/7$ is the determinant in §4. With four matched elements, we use nonnegative exponents $y_i<21q$ of fixed sum $40q-1$, where $q$ is a prime just below $B/2$. The matched elements have the same unit residue at the primes of $\mathfrak Q$. Their ratios therefore give three independent exponent variables. The fourth exponent keeps a common reference term constant across all columns. It drops out by the product formula.

The strip in the remaining variable has width eight. Two translations preserve this width up to an arbitrarily small loss and force row independence. In units of $q\log p/3$, the local order contributes 40, the main height costs at most $2\cdot8$, and the four ideal corrections cost at most $4\cdot21\delta$. Failure of the bound would force
$$
                     40\le 16+84\delta.
$$
Thus every fixed $\delta<2/7$ works. This argument adapts [Pasten's interpolation and determinant, §§2–4](https://arxiv.org/pdf/2612.02284#page=2).

## 2. A single finite rank test

Set $T_n=\{t\in\{0,\ldots,20\}^4:\sum_i t_i=n\}$. For $n=39$ test the eight values
$$
            X=j-\left\lfloor(t_1+2t_2+3t_3)/4\right\rfloor,
                      \qquad 0\le j<8,
$$
at all 6,160 points. Give $X$ weight two and each $t_i$ weight one. For a polynomial of weight at most 39, vanishing on these points forces vanishing identically in $X$ for each $t\in T_{39}$.

Section 2 specifies every row of the integer matrix. Remainder division eliminates the low powers of $X$, and mixed differences supply equations in the 9,420 remaining coefficients. Full column rank modulo 65,521 proves that an integer minor is nonzero. Its prime divisors are finite in number. This gives the same rank for all sufficiently large auxiliary primes, which is enough in the asymptotic argument.

Cyclic permutation of the four coordinates covers every phase because 39 is prime to four. Multiplication by a coordinate and descent cover the lower layers. Section 3 then lifts the calculation to the growing grid using the binomial theorem in prime characteristic and a block triangular evaluation matrix. This lifting argument is necessary for the uniform conclusion.

## 3. Replay

From the repository root, with a C++17 compiler available, run

```sh
python3 scripts/trace_four_rank.py
```

The [Python driver](../scripts/trace_four_rank.py) compiles the [integer calculation](../scripts/trace_four_rank.cpp) in a temporary directory. It expects a $10080\times9420$ matrix of rank 9420 over $\mathbf F_{65521}$. The program builds the matrix from the grid and uses no precomputed data. Allow several minutes and roughly 700 MiB of memory.

[TraceFourBounds.lean](../lean/TraceFourBounds.lean) checks coefficient sums, the range of layers, the strict determinant margin and the final exponent comparisons. The rank calculation is external to Lean. The arguments transferring it to growing grids, then to height and conductor bounds, are written mathematics.
