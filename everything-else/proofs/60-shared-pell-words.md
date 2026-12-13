# Repeated words in a square-root continued fraction

Let $m\ge2$ be a nonsquare integer, $t=\lfloor\sqrt m\rfloor$, and let $B$ be a digit word starting at two distinct positions modulo the minimal period of $\sqrt m$. The closing digit $2t$ is included and occurrences may overlap. Then its continuant satisfies
$$
                      K(B)<\sqrt m+t<2\sqrt m.
$$
The coefficient 2 is optimal over all nonsquare radicands. On a benchmark row this gives $K(B)<2\sqrt{169x^2+1}/p\ll x^{1/4}$, uniformly in the position, the distance and the digits.

## Two reduced states

Write $s=\sqrt m$ and take two distinct states $\alpha=(s+P)/Q$, $\eta=(s+S)/T$ with integral $0\le P,S\le t$, positive $Q,T$, conjugates in $(-1,0)$ and integral $Q_-=(m-P^2)/Q$, $T_-=(m-S^2)/T$. The usual periodic complete quotients satisfy these conditions. The calculation also works across different cycles of such states at the same $m$. [Beukers, Theorems 8.2.1–8.2.4](https://webspace.science.uu.nl/~beuke106/getaltheorie/getalscript.pdf#page=90)

The nonzero integer
$$
 I=QT(\alpha-\eta)(\alpha'-\eta')=2m-2PS-TQ_--QT_-
$$
satisfies
$$
 |1/\alpha-1/\eta|\,|\alpha'-\eta'|
      =\frac{|I|}{(s+P)(s+S)}.
$$
Equality of either conjugate pair would give $Q=T$ and $P=S$ by irrationality of $s$.

Suppose the states share a forward word $B$ and a backward word $C$ read in reverse chronological order. For any word $A$ put $k_A=K(A)$ and $c_A=K(A\text{ with last digit removed})$, with $(k,c)=(1,0)$ for the empty word. The two numbers $1/\alpha,1/\eta$ belong to the same continued-fraction interval $[0;B,\ldots]$. Its rational endpoints have denominators $k_B,k_B+c_B$ and cross-determinant of absolute value one. Their distance is $1/(k_B(k_B+c_B))$. Likewise $-\alpha',-\eta'$ share the backward digits because the recurrence gives $-\alpha_i'=1/(a_{i-1}+(-\alpha_{i-1}'))$. The two irrational values are interior in each interval. Multiplying the strict width inequalities gives
$$
 k_B(k_B+c_B)\,k_C(k_C+c_C)
      <\frac{(s+P)(s+S)}{|I|}.
$$
Taking $C$ empty proves the first assertion. In particular any word of length $r$ with $F_{r+1}\ge2\sqrt m$ identifies its reduced state uniquely, since $K(B)\ge F_{r+1}$ for positive digits ($F_1=F_2=1$). The integrality calculation and the deductions from the interval widths are kernel-checked. [Lean statements](../lean/SharedPellWords.lean)

## Why the coefficient is sharp

For odd $a\ge3$ set $t=(a+1)^2/2$ and $m=t^2+a+2$. Then $t=\lfloor\sqrt m\rfloor$, the first complete denominator is $Q_1=a+2$, and the first periodic digit is $a$ since $2t=a(a+2)+1$. Next $P_2=t-1$, $Q_2=a+1$ and the second digit is again $a$. The period exceeds three. The first two denominators exceed one, and length three would require $Q_2=Q_1$ by reflection (equivalently $P_3=t$ would give $Q_2=(m-t^2)/Q_3=Q_1$ at the closing state $Q_3=1$). The palindrome preceding $2t$ therefore contains $(a,a)$ at two distinct positions, possibly overlapping. Its continuant is $a^2+1$ and $(a^2+1)/\sqrt{t^2+a+2}\to2$. At $a=11$, $m=5197$ has odd period 17. Sharpness on the sparse benchmark itself remains open. [Integer-arithmetic replay](../scripts/benchmark_shared_words.py)
