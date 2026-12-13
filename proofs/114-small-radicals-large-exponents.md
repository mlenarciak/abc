# Small radicals and large exponents in integer abc triples

The [nine-page paper](../papers/small-radicals-large-exponents.pdf) and [TeX source](../papers/small-radicals-large-exponents.tex) present a proposed improvement for independent review. This is a bound on the **double logarithm** of the height. For the subsequent proof of integer abc see [Note 00](00-effective-abc.md).

## 1. Leading constant and a choice of summand

Let $a+b=c$ with $a,b$ coprime positive integers. Write
$$
 R=\operatorname{rad}(abc),\quad U=\log R,\quad H=\log c,\quad L=\log H,\quad e_p=v_p(abc).
$$
All logarithms are natural. As $c\to\infty$, Theorem 1 of the paper gives
$$
                    \limsup \frac{L\log U}{U}\le\frac13 .
$$
In fact write
$$
 V_X=\sum_{\substack{p\mid X\\ e_p>H/(U\log U)}}\log p,\qquad
 V_*=\min_{X=a,b,c} V_X .
$$
The bound is
$$
        L\le(1+o(1))\left(\frac{V_*}{\log(2+V_*)}
                            +\sqrt{\tfrac83 U\log U}\right).
$$
The three sets of primes are disjoint, giving $V_*\le U/3$. A prime factor of a side contributes nothing to $V_X$ if its exponent is below the cutoff, regardless of its size. For example, when a side has log radical $o(\sqrt U(\log U)^{3/2})$, the estimate gives $L\le(\sqrt{8/3}+o(1))\sqrt{U\log U}$.

The scale $U/\log U$ comes from [Pasten, Theorem 1.1](https://arxiv.org/pdf/2612.02284v1#page=1). The argument here keeps the leading constant in the determinant and integrates bounds at varying exponent cutoffs. The other global input is the product of valuations estimate
$\sum_{p\mid abc}\log e_p\le(8/3+o(1))U$ from [Pasten, Theorem 1.10](https://arxiv.org/pdf/1705.09251#page=8).

## 2. A profile for arbitrary subsets

Choose a side $X$ and a subset $S$ of the primes dividing the other two sides. Put
$$
 k=|S|,\quad M_S=\sum_{p\mid abc/X,\ p\notin S}e_p\log p,\quad
 T=\log\frac{H}{1+M_S}.
$$
Whenever $T\to\infty$, Theorem 2 gives the uniform bound
$$
 T\le\frac{V_X}{\log T}
        +\sum_{p\in S}\log\left(2+\frac{k\log p}{T}\right)+o(T).
$$
To see how this produces the first estimate, put $T_0=\log(H/U)$ and take all primes on the other two sides with $e_p>\exp((1-s)T_0)$, for fixed $0<s<1$. This gives $T\ge sT_0-o(1)$. On integrating the resulting lower bounds on the number of selected primes, a prime contributes only $\min(1,\log e_p/T_0)$. This connects the determinant bound directly to the product of valuations.

The determinant in §§2–3 uses integer multipliers of rounded rational powers. Matching them in a common residue class and, when needed, a real interval permits the same calculation with any of the three sides. A prime chosen close to the index bound and an elongated interpolation region control the loss in the ratio of the two row counts. The argument allows the common residue to be a nonunit.

## 3. What approaching the limit would require

For $L/\sqrt{U\log U}\to\infty$, sections 5–6 give
$$
     \log(c/X)\le H^{o(1)},\qquad
     \max_{p\mid abc}e_p\le (1+o(1))E,\qquad E=\frac H{L\log L}.
$$
The first estimate uses [Pasten, Theorem 2.1](https://arxiv.org/pdf/2312.03566#page=3) on approximation in a multiplicative group. The same local estimate implies that a prime with exponent at least a fixed positive multiple of $E$ has $\log p\ge(1-o(1))L$. The upper bound for the modulus in §5 rules out every exponent $\ge E/g$ for any fixed $0<g<1$.

Consequently, if $L\log U/U\to1/3$, then **on each side**
$$
       \log\operatorname{rad}(X)\sim U/3,\qquad
       \sum_{p\mid X}\left|\frac{e_p}{E}-1\right|\log p=o(U).
$$
Thus for each fixed $0<\eta<1$, exponents between $(1-\eta)E$ and $(1+\eta)E$ must carry all but $o(U)$ of the log radical and all but $o(H)$ of the log size on each side. This is a necessary condition. It gives no examples approaching the limit.

## 4. Verification

- [ExponentProfile.lean](../lean/ExponentProfile.lean) proves short-interval prime divisibility and the finite weighted lower-sum inequality, including the quadratic optimization.
- [ExponentLimit.lean](../lean/ExponentLimit.lean) proves the comparison for the least of three, the monotonicity of $v/\log(2+v)$ and the eventual bound at each constant above $1/3$, given the first estimate of Theorem 1 and $V_*\le U/3$.
- [Exact arithmetic replay](../scripts/one_summand_check.py) checks 1,976 prime blocks, 468 row counts, 19,440 profile cases and 197,190 signed rounding cases.

The asymptotic determinant and the profile estimates are written arguments. Integer abc would require $H\le(1+o(1))U$, far stronger than the bound for $L$ here.
