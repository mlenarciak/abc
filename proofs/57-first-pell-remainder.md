# A lower bound for the first Pell remainder

Let $m>4$ be a nonsquare integer and let $U,p$ be positive integers with $p\ge2$ and $U^2-mp^2=-1$. Suppose $e=U+p\sqrt m$ is the fundamental unit greater than one at the positive real embedding of the **maximal order** of $\mathbf Q(\sqrt m)$. Put $t=\lfloor\sqrt m\rfloor$. The first complete-quotient denominator of the ordinary continued fraction of $\sqrt m$ is $Q_1=m-t^2$. Then
$$
 \log Q_1\ \ge\ \frac{\log(m/4)\,\log m}{4\log e+\log(m/4)}.
$$
This bounds the distance from $m$ to the square immediately below it. The statement allows composite $p$ and nonsquarefree $m$.

## Proof by comparing the two real embeddings

Write $d=Q_1$ and $\gamma=(t+\sqrt m)/\sqrt d>1$. Choose a nearest integer $n$ to $\log e/\log\gamma$. We have $e>2\sqrt m>\gamma$, so $n\ge1$. Consider the algebraic integer
$$
 A=e(t-\sqrt m)^n\in\mathbf Z[\sqrt m].
$$
The magnitudes of its two conjugates are $d^{n/2} e/\gamma^n$ and $d^{n/2}\gamma^n/e$, since the conjugate of $e$ is $-1/e$. The nearest-integer choice bounds both by $d^{n/2}\sqrt\gamma$.

To see that $A$ is irrational, suppose it were a rational integer. Its norm would be its square and also $-(-d)^n$. Thus $n$ is odd, $d=h^2$ for a positive integer $h$, and $|A|=h^n$. At the positive embedding this implies $e=\beta^n$ with $\beta=(t+\sqrt m)/h>1$. Both $\beta$ and $\beta^{-1}$ are integral over the maximal order, since their $n$th powers are units. They belong to the same quadratic field, so $\beta$ is a unit of the maximal order. For $n>1$ it would lie strictly between 1 and the fundamental unit. For $n=1$ comparison of the coefficients of $\sqrt m$ gives $p=1/h$, contrary to $p\ge2$. This argument also covers the case where $\mathbf Z[\sqrt m]$ is a proper suborder.

The coefficient of $\sqrt m$ in $A$ is therefore a nonzero integer. The difference of its conjugates has magnitude at least $2\sqrt m$, giving $m\le d^n\gamma$. Since $\gamma<2\sqrt{m/d}$, we obtain the exact power inequality
$$
                         m<4d^{2n-1}.
$$
By the nearest-integer choice, $2n-1\le2\log e/\log\gamma$. Also $\log\gamma\ge(\log m-\log d)/2$. Combining these inequalities gives
$$
 4\log e\,\log d\ \ge\ \log(m/4)(\log m-\log d),
$$
which proves the stated bound.

## The next square and rational approximations

The gap above $m$ obeys the same exponent. In fact, for $m>9$, $a=\lceil\sqrt m\rceil$, and $d_+=a^2-m$, **every** integral solution $U,p>0$ of $U^2-mp^2=-1$ satisfies
$$
 \log d_+\ \ge\ \frac{\log(m/9)\,\log m}{4\log e+\log(m/9)}.
$$
Here $p=1$ is allowed and the unit may be a proper power.

More generally take positive integers $a,q$, $d=|a^2-mq^2|$, $B=a+q\sqrt m$, and $K=m^2/B^2$. If $K>1$, then
$$
 \log d\ \ge\ \frac{\log K\,\log(mq^2)}{4\log e+\log K}
$$
under either of two hypotheses. Above $\sqrt m$, meaning $a^2>mq^2$, any integral negative Pell unit works. Below $\sqrt m$, assume maximal-order fundamentality and $q<p$. This applies in particular to early convergents $a/q$ satisfying $a+q\sqrt m<m$ and the appropriate denominator condition.

For the proof put $\gamma=B/\sqrt d>1$ and take $n$ nearest to $\log e/\log\gamma$. Since $B<m$, $e>\sqrt m>\sqrt\gamma$ and $n\ge1$. The conjugates of $A=e(a-q\sqrt m)^n$ again have magnitude at most $d^{n/2}\sqrt\gamma$. Above $\sqrt m$, the norm of $A$ is strictly negative, so $A$ is irrational. Below $\sqrt m$, rationality would force $d=h^2$ and $e=(B/h)^n$. The same maximal-order argument excludes $n>1$, and $n=1$ would give $q=hp$. Hence $m\le d^n\gamma$ and $d^{2n-1}\ge K$. Now use $2n-1\le2\log e/\log\gamma$ and $2\log\gamma\ge\log(mq^2)-\log d$. For the upper adjacent square take $q=1$ and observe $a+\sqrt m<3\sqrt m$, hence $K>m/9$. The logarithmic lower bound increases with $K$.

The Lean companion proves conjugate separation, the power inequality from the two absolute-value bounds, the adjacent-square cutoffs and the logarithmic optimization. The choice of the nearest power, the conjugate bounds for this arithmetic element and the maximal-order argument above are written proofs. [Lean statements](../lean/FirstPellRemainder.lean)

## Consequence for the benchmark

Let $x=29^{227+256j}$, $j\ge0$, $U=13x$, and $m=(U^2+1)/p^2$ for a prime $p$ satisfying $p^2\mid U^2+1$ and $p^4\ge x^3$. The maximal-order hypothesis follows from the supported Pell unit theorem. [Note 12](12-supported-pell-units.md)

For $\theta=\log p/\log x\le1-\epsilon$ with fixed $\epsilon>0$, set $s=1-\theta$. Here $m\ge169x^{2s}>4$, $e<27x$, and $\log(m/9)$, $\log(m/4)$ and $\log m$ all exceed $2s\log x$. The function $u\mapsto u/(4\log e+u)$ is increasing. Substitution thus gives the explicit bound
$$
 \frac{\log Q_1}{\log x}\ \ge\
 \frac{2s^2}{2+s+2\log(27)/\log x}.
$$
The same explicit lower bound holds with $d_+$ in place of $Q_1$. In particular both adjacent square gaps are at least $x^{2(1-\theta)^2/(3-\theta)-o(1)}$. The error is uniform on $3/4\le\theta\le1-\epsilon$. At $\theta=4/5$ the limiting exponent is $2/55$, and at $\theta=6/7$ it is $2/105$. These include the transition points where successive even-degree Pell-form estimates meet. The exponent tends to zero as $\theta\to1$. The unconditional logarithmic bound above still applies for $m>4$.

For an exact check on a smaller supported square-divisor row, $U=13\cdot29^3=317057$, $p=5$ gives $m=4021005650$, $t=63411$, $d=50729$, $n=2$ and $A=38047+\sqrt m$. The prime is below the exceptional size threshold. Dropping maximal-order fundamentality can make $A$ rational even with $m>4$: for $m=5$ and $e=(2+\sqrt5)^3=38+17\sqrt5$, one has $d=1$, $n=3$ and $A=-1$, violating $m<4d^{2n-1}$. The checker compares quadratic integers to select $n$ without floating-point logarithms. [Exact arithmetic check](../scripts/benchmark_first_pell_remainder.py)
