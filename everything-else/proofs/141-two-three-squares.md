# Rational squares from powers of two and three

[Paper 45](../papers/two-three-squares.pdf) · [TeX](../papers/two-three-squares.tex) · [Complete Lean proof](../lean/TwoThreeSquares.lean) · [Exact Python checks](../scripts/two_three_squares.py)

For integers $m,n$, the positive rational solutions of $y^2=1+2^m+3^n$ are exactly the seven columns below.

| $m$ | 1 | 5 | 3 | −2 | −2 | −4 | −6 |
|---|---|---|---|---|---|---|---|
| $n$ | 0 | 1 | 3 | 0 | −2 | −2 | −4 |
| $y$ | 2 | 6 | 6 | 3/2 | 7/6 | 13/12 | 73/72 |

[Leitner, Theorem 3.1](https://www.numdam.org/item/10.5802/jtnb.773.pdf#page=6) gives the nonnegative cases. The Lean theorem `TwoThreeSquares.square_iff` proves the classification over **all integer exponents** with rational square roots and gives witnesses. The field restriction matters. The [example in Zannier's survey, p. 434](https://www.numdam.org/article/JTNB_2005__17_1_423_0.pdf#page=12) also discusses roots over a number field.

## Why the negative signs are manageable

The reduced denominator forces every negative exponent to be even. With both exponents negative we need to decide when $1+x^{-2}+y^{-2}$ is a rational square for $x,y$ powers of two and three. The larger denominator suffices for a more general statement.

Let $x>y\ge1$ be coprime integers and let $x$ be a prime power. If $z^2=x^2y^2+x^2+y^2$, then one of $z-y,z+y$ is a multiple of $x^2$. For $x$ even the two factors are even, one has 2-adic valuation one, and their product is a multiple of $2x^2$. Now $z+y\ge x^2$, whereas

$$
 (x^2-y)^2-z^2=x^2\big(x^2-(y+1)^2\big)\ge0.
$$

Thus equality holds, giving $x=y+1$. Conversely $z=xy+1$ works in that case. The consecutive powers of two and three give the three pairs in the final columns.

The Python check examines all 144 residue pairs modulo 12 once $m\ge4,n\ge2$ and independently searches the signed box $[-128,128]^2$. The full statement follows from the Lean proof. This special equation leaves the broader question about square values of sums of units open.
