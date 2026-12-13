# A mean bound for Fermat quotients of power products

For multiplicatively independent $u,v\in\mathbb Q^\times$ and integers $i,j$ not both zero, put $B=\max(|i|,|j|)$. For any fixed $0<\delta<1$, consider the odd primes $p\le Y$ away from the support of $u,v$ with
$$
          v_p((u^iv^j)^{p-1}-1)\ge Y^\delta h(u)h(v).
$$
Here $h$ is the logarithm of the larger of the reduced absolute numerator and denominator. By [Paper 32](../papers/mean-power-products.pdf) ([source](../papers/mean-power-products.tex)), these primes satisfy
$$
       \sum_p\log p\ll_\delta Y^{1-\delta/3}(\log Y)^{1/3}+\log(2B).
$$
The pair $(i,j)$ is fixed throughout the sum but may depend on $Y$. The main term depends on the heights of the two generators through the cutoff. The size of the exponents enters only through the additive term.

## The field version

Let $F$ be a number field with automorphism $\sigma$. Use multiplicatively independent $\alpha_1,\ldots,\alpha_k$ in $F^\times$ and linearly independent columns $b_i\in\mathbb Z^k$ for $1\le i\le s\le k$ with entries bounded in absolute value by $B$. Fix positive integers $A_i$. Take prime ideals $\mathfrak p$ of ramification index one above odd $p\le Y$ such that $\alpha_j,\sigma\alpha_j$ are units there and
$$
   \alpha_j^p\equiv\sigma\alpha_j\bmod\mathfrak p,\qquad
   v_{\mathfrak p}\left(\frac{(\alpha^{b_i})^p}{\sigma(\alpha^{b_i})}-1\right)\ge A_i.
$$
Write $h_j=h(\alpha_j)$ for the absolute logarithmic heights, $h_0=\min(1,\min_j h_j)$, $T=\max(1,\prod_i A_i/\prod_j h_j)$ and $a=\min_i A_i$ if $s=k$, $a=1$ otherwise. Theorem 1 gives
$$
     \frac{\sum_{\mathfrak p}\log\mathrm N\mathfrak p}{[F:\mathbb Q]}
       \ll k^2\left(Y\left(\frac{\log(\mathrm eT)}T\right)^{1/(k+1)}
                  +\frac{\log(2kBa/h_0)}a\right)
$$
with an absolute constant. In a quadratic field, conjugation gives exponent $p+1$ for norm-one generators at inert primes. The identity gives exponent $p-1$ at split primes.

## Why the generator heights suffice

[Jaswal, Theorem 1.4 and Section 5](https://hexagonmath.org/pdf/2612.00638v1#page=4) treat simultaneous depths for independent positive rational generators. Paper 32 pairs rows in a single determinant, using the weighted interpolation of [Paper 30](../papers/weighted-jets-and-orders.pdf) to put the tested products in the derivative directions.

After a change of basis to generators $Z$, two progressions give pairs $Z^{t-p}\sigma Z$ and $Z^t$. At a place maximizing the first coordinate in absolute value, every source precedes its target. A unit lower triangular operation can therefore use all pairs simultaneously. This also works when the additive coordinate is dropped, which avoids a logarithmic loss for large thresholds.

The estimate controls a sum over primes. It permits individual primes with high valuations and gives no parity information.

## Verification

[Lean](../lean/MeanPowerProducts.lean) checks selected steps including the order comparison, determinant preservation, factorial loss and product count. [Arithmetic controls](../scripts/mean_power_products.py) test 1,144,600 pairs, 48 modular ranks, 4,480 rational and 2,912 Gaussian local cancellations. The interpolation and global height argument remain written proofs for independent review.
