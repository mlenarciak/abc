# 00I. The optimal abc multiplier

[Paper](../papers/the-optimal-abc-multiplier.pdf) · [LaTeX](../papers/the-optimal-abc-multiplier.tex) · [Verification](../upstream/optimal/README.md) · [Lean endpoints](../upstream/optimal/ABCOptimal.lean)

## Which exponent is being used?

Take a primitive positive triple $a+b=c$. Write $P=\operatorname{rad}(abc)$ and $S_\delta=c/P^{1+\delta}$ for $\delta>0$. The best uniform multiplier is $\sup S_\delta$. The [original Lean threshold](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Statement.lean#L31-L48) bounds the logarithmic height using a defect $\eta$ with $(1-\eta)(1+\delta)\ge1$. We compare indices using the same tower

$$
T_j=2^{\left(2^{2^{50j}}\right)^3}.
$$

Our starting point is the [shifted estimate](00g-from-local-savings-to-integer-abc.md). Its proof uses [OpenAI's construction](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1). The integer index in this note is

$$
j(\delta)=\max\left(38,\left\lceil
\frac{1440000+1235716\delta}{346573\delta}\right\rceil\right).
$$

| $\delta$ | Index in this note | Original log bound at $\eta=\delta/(1+\delta)$ | Original search cutoff |
|---|---:|---:|---:|
| $1/4$ | 38 | 320,000 | 384,000 |
| $1/10$ | 46 | 704,000 | 768,000 |
| $1/100$ | 420 | 6,464,000 | 6,528,000 |
| $1/1000$ | 4159 | 64,064,000 | 64,128,000 |

If $0<\eta<1/2$ and $(1-\eta)(1+\delta)\ge1$, the original index $i=\lceil64000/\eta\rceil$ satisfies $i>3368j$ throughout and $i>15241j$ when $j>38$. Both integer factors are sharp for these two formulas. See [IndexComparison](../upstream/optimal/IndexComparison.lean). These immense bounds give no practical estimate of the size of the first exception.

## Keeping every maximizer

For $H=\log c\ge T_{j(\delta)}$ the [extra margin](../upstream/optimal/Surplus.lean) gives

$$
(1+\delta/10^6)H<(1+\delta)\log P .
$$

Thus $S_\delta<c^{-\delta/10^6}<2^{-\delta}=S_\delta(1,1,2)$. Even if the best multiplier is below one, every maximizer lies in the list $c<3^{T_{j(\delta)}}$. The same list works for every larger increment. The [bridge](../upstream/optimal/OptimalBridge.lean) recovers the original effective specification with its precise definitions of the optimal value and its rational approximations. The [search proof](../upstream/optimal/SmallComputable.lean) uses integer arithmetic for rational increments.

## Equal scores

The fundamental distinction is between an ordered triple and its numerical data $(P,c)$. For instance $(1,18,19)$ and $(3,16,19)$ both give $(114,19)$. At a nonintegral rational exponent, equality forces the same numerical pair by prime valuations and squarefreeness. The paper also treats transcendence at changes of winning pair and gives an explicit interval around rational points. Section 6 identifies which results are in this Lean graph.
