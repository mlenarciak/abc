# Smaller cutoffs for the signed integer inequality

[Integer abc](../../README.md) · [Four-page refinement](../papers/interpolation-and-the-abc-index.pdf) · [Lean entry](../upstream/widecap/ABCWideCap.lean) · [How to verify](../upstream/widecap/README.md)

Let $a,b,c$ be nonzero integers with $a+b+c=0$ and $\gcd(a,b)=1$. Write $Z=\max(|a|,|b|,|c|)$ and $P=\operatorname{rad}(abc)$. With $\delta>0$ put

$$d=1+1/\delta,\qquad T_j=2^{(2^{2^{50j}})^3},\qquad J(d)=\max\{16,\lceil1.403454d+0.259686\log d+1.597\rceil\}.$$

For $j=J(d)$ the new estimate gives

$$Z<3^{T_j}P^{1+\delta},\qquad \log Z\ge T_j\ \Longrightarrow\ Z<P^{1+\delta}.$$

The signed theorem [at exponent 11/10](../upstream/widecap/WideCapSigned.lean) has a particularly simple integer form. For $Z\ge3^{T_{18}}$ it gives $Z^{10}<P^{11}$. These cutoffs are still far outside the reach of exhaustive enumeration.

## What changed

The four arguments build on [OpenAI’s proof](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1) and the [clipped count](00o-clipped-count-and-square-divisors.md). Each row gives the index of a sufficient tower for both the inequality and the [exact multiplier search](00i-optimal-multiplier.md).

| Argument | Lean | $1+1/10$ | $1+1/15$ | $1+1/63$ | $1+1/100$ | $1+1/127$ | $1+1/1000$ |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [00T. Variable derivative radius](../papers/a-smaller-integer-abc-search.pdf) | [Jet](../upstream/jet/README.md) | 38 | 53 | 203 | 318 | 402 | 3111 |
| [00U. Shared interpolation](../papers/shared-interpolation.pdf) | [Cap](../upstream/mixed/README.md) | 22 | 30 | 112 | 175 | 221 | 1705 |
| [00V. Multiplicative correction](../papers/multiplicative-correction.pdf) | [Patch](../upstream/bezout/README.md) | 19 | 26 | 94 | 146 | 184 | 1409 |
| [00W. Larger degree allowance](../papers/interpolation-and-the-abc-index.pdf) | [WideCap](../upstream/widecap/README.md) | 18 | 25 | 93 | 145 | 183 | 1409 |

## Exact search and comparisons

For $\delta=p/q$ with $p,q$ positive integers, let $k$ be the smallest integer with $2^kp\ge p+q$. The last row uses

$$I=\max\{16,\lceil\min(1.429423d+1.93527,\ 1.403454d+0.180002k+1.597)\rceil\}.$$

[WideCapCut](../upstream/widecap/WideCapCut.lean) computes $I$ in integers. Every optimizer of $c/\operatorname{rad}(abc)^{1+\delta}$ over positive primitive sums $a+b=c$ has $c<3^{T_I}$. The strict comparison with $1+1=2$ ensures that a tie cannot escape the search. [WideCapSearch](../upstream/widecap/WideCapSearch.lean) compares rational powers exactly.

For $d>2$, $8000 I<\lceil64000d\rceil$. For $I>16$, the integer factors improve to $37042$ against $\lceil64000d\rceil$ and $40807$ against $\lceil64000(d+1)\rceil$. At $d=9.83952$ one has $I=17$ and the comparison indices are $629730$ and $693730$. Raising either of the latter two factors by one fails. Sharpness here concerns the displayed index rules only.

Reproduce the numerical tables with [index_tables.py](../upstream/widecap/index_tables.py) using Python 3.11 or newer. It uses rational intervals for logarithms. See [output](../upstream/widecap/index_tables.txt) for the witnesses and the 21 cost comparisons between consecutive towers. A [separate moment theorem](../upstream/moments/README.md) isolates the best possible constraint from the two input moments alone.
