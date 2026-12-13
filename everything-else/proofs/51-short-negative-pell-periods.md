# The negative-Pell period of a benchmark exception is at least nine

Let $j\ge0$, $b=227+256j$, $x=29^b$, $U=13x$, and let $p$ be a prime with $p^2\mid U^2+1$ and $p^4\ge x^3$. Set $m=(U^2+1)/p^2$, including its square factor. **The minimal period length of the ordinary simple continued fraction of $\sqrt m$ is odd and at least nine.** The exclusion holds from the first row, $b=227$.

## Reduction to three partial quotients

Write $m=Df^2$ with $D$ squarefree. The unit $U+pf\sqrt D$ is the smallest unit greater than 1 at the positive real embedding of the maximal order. It is also a unit in the suborder $\mathbf Z[\sqrt m]$, so it is the first positive negative-norm solution in that order. The classical continued-fraction theorem for a nonsquare integer $m$ gives odd period and fundamental convergent $U/p=[t;a_1,\ldots,a_{L-1}]$, where $t=\lfloor\sqrt m\rfloor$, the period ends in $2t$, and the preceding word is a palindrome. Here $m$ cannot be square since $(U+1)^2>U^2+1>U^2$. [Note 12, the fundamental unit](12-supported-pell-units.md) · [Palindromic period, Proposition 30.14](https://math.uwaterloo.ca/~f2alfais/notes/pm340-notes.pdf#page=170) · [Mollin, Theorem 2.1 and Remark 2.1 on the fundamental convergent](https://www.m-hikari.com/imf-2010/25-28-2010/mollinIMF25-28-2010.pdf#page=3)

Write $d=m-t^2$, $A=\lfloor2t/d\rfloor$, $R=2t-Ad$. In the complete-quotient recurrence $P_0=0,\ Q_0=1,\ a_0=t$,
$$
 P_{i+1}=a_iQ_i-P_i,\quad Q_{i+1}=(m-P_{i+1}^2)/Q_i,\quad a_i=\lfloor(t+P_i)/Q_i\rfloor .
$$
Thus $P_1=t,Q_1=d,P_2=t-R,Q_2=1+AR$. For $L>2$, $R>0$, since $R=0$ would give $P_2=t,Q_2=1,a_2=2t$. Hence the second digit $B$ has $AB\le2t/R$. At period 1 the denominator is 1, at period 3 it is $A^2+1$, and at period 5 it is $(AB+1)^2+A^2$. The latter two denominators are at most $13m$. Indeed $A\le2t$ and $AB\le2t$. Since $m\le170\sqrt{x}$, this would give $x^{1/4}\le2210$, impossible already at $b=227$.

Suppose $L=7$, with six digits $A,B,C,C,B,A$. Put
$$
 T=Ad-B(1+AR),\quad E=d-BR,\quad Q=E+BT .
$$
Here $T\ge0$ is the remainder on dividing $Ad=2t-R$ by $1+AR$, and $AE=B+T$ implies $E\ge1$. Direct computation gives $P_3=t-T,\ Q_3=Q$. For the latter use
$$
 (1+AR)Q_3=d+(2t-T)T=d+RT+B(1+AR)T,\qquad d+RT=E(1+AR).
$$
Running the complete-quotient recurrence backwards from $P_7=t,Q_7=1$ gives $Q_6=d$, $P_6=P_2$, $Q_5=Q_2$, $P_5=P_3$, and $Q_4=Q_3$, using the palindrome. Let $h=t-P_4$, so $0\le h\le t$, by the complete-quotient inequalities $0\le P_4\le t$. Then
$$
 Q^2=d+(2t-h)h,\quad CQ=2t-T-h,\quad 2t=ABR+B+T+R.
$$
Let $S=AB+1,\ Y=CS+A$. The half-word matrix has rows $(Y,S),(BC+1,B)$. Multiplying it by its transpose in the convergent gives
$$
 p=Y^2+S^2,\qquad U=t p+(BC+1)Y+BS. \tag{1}
$$

## Uniform integer bounds

Since $U^2=mp^2-1\ge t^2p^2$, the size condition implies $p\ge t^3/13^3$. Also $S\le4t/R,\ A\le2t/R,\ C\le2t/Q$, so $p\le2Y^2\le288t^4/(R^2Q^2)$. With $K=288\cdot13^3=632736$, we have
$$
 R^2Q^2\le Kt,\qquad R^2 h\le K. \tag{2}
$$
Indeed $CQ=2t-T-h\le2t$ and $C\ge1$ also give $Q\le2t$. The second inequality follows from $Q^2=d+h(2t-h)\ge th$.

Suppose first $T\ge1$. Since $A=(B+T)/E\le B+T$, the formula for $2t$ gives $2t\le3(B+T)BR$. Combining $Q\ge BT$ with (2) gives $RB T^2\le(3K/2)(B+T)$, hence $RT\le3K$ since $B+T\le2BT$. Write $W=3K$. If $B\le K(1+T+R)$, then $E\le B+T\le K(1+2W)+W$. Otherwise $ABR=2t-(B+T+R)\ge B^2/K$, using $t\ge B^2/K$ and $B^2/K>B+T+R$. Thus $E\le KR(1+T)\le2KW$. In particular
$$
 R,T\le W,\qquad h\le K,\qquad E\le E_0=\max(K(1+2W)+W,\,2KW).
$$

Substitute $B=AE-T$, $d=BR+E$ into $Q^2=d+(Ad+R-h)h$. This gives a quadratic $c_2A^2+c_1A+c_0=0$, where
$$
\begin{aligned}
 c_2&=E^2T^2-ERh,\\
 c_1&=2E^2T-ER-2ET^3-Eh+RTh,\\
 c_0&=E^2-2ET^2-E+RT-Rh+T^4+h^2.
\end{aligned}
$$
If the polynomial is nonzero, its positive integer root satisfies $A\le 1+\max(|c_1|,|c_0|)$, including the linear case. The following explicit upper bounds suffice:
$$
\begin{aligned}
 C_1&=2E_0^2W+E_0W+2E_0 W^3+E_0 K+WK,\\
 C_0&=E_0^2+2E_0W^2+E_0+W+WK+W^4+K^2,\\
 A_0&=1+\max(C_0,C_1),\quad B_0=A_0 E_0,\quad d_0=B_0 W+E_0,\\
 t_0&=\lfloor(A_0d_0+W)/2\rfloor,\quad C_*=(A_0+1)W+2 .
\end{aligned}
$$
For $C\le C_*$ use $Q\ge BT$ and $2t=ABR+B+T+R$. Formula (1) is increasing in its nonnegative arguments. Substituting $A_0,B_0,C_*,t_0$ gives a 310-digit upper bound for $U$, whereas $13\cdot29^{227}$ has 334 digits.

If the quadratic vanishes identically, its first two coefficients give $h=ET^2/R$ and $ET(2R-T)=R(R+T^3)$, so $2R-T>0$. Substituting in the constant term and clearing denominators gives
$$
 (R+T^3)(R-T^3-T)(R^2-RT-T^4)=0.
$$
Vanishing of the last factor would make the integer $1+4T^2=(2R/T-1)^2$ a rational square and hence an integer square. It lies strictly between the squares of $2T$ and $2T+1$. Thus $R=T^3+T,\ E=T^2+1,\ h=T$. The central digit then satisfies $C=B+T^3/(1+AR)$, strictly between $B$ and $B+1$. This contradicts integrality.

## The remaining period-seven template

For $T=0$, one has $B=AE,\ Q=E,\ d=E(1+AR)$ and
$$
 E^2=E(1+AR)(1+Ah)+h(R-h).
$$
If $h=0$, then $E=1+AR>R$ and $E\mid2t=A E^2+R$, a contradiction. Thus $h\ge1,\ R\le\lfloor\sqrt K\rfloor,\ h\le K$. Here $\lfloor\sqrt K\rfloor=795$, and the numerical certificate uses the upper bound $R\le796$. If $h\ne R$, then $E\mid h(R-h)$, hence $E\le K^2$. Also $E^2\ge d$ gives $A\le E$. Using $B=AE,\ d=E(1+RA),\ 2t=Ad+R,\ C\le2t$ in (1) gives a 183-digit upper bound. This is again smaller than $13\cdot29^{227}$.

If $h=R$, let $F=1+RA$. Now $E=F^2,\ d=F^3,\ B=AF^2,\ C=AF,\ 2t=AF^3+R$. Equation (2) gives $R^3\le K<86^3$. For each $1\le R\le86$ and $j_0=0,1,2$, an exact finite sieve excludes the template. Use the primes $2,3,5,7,13,17,37,61,67,97,673$. Each satisfies $29^{768}\equiv1\bmod\ell$ and is smaller than the benchmark $p$. For every $A\bmod\ell$, compute $S,Y,p$ by (1). Discard $p\equiv0\bmod\ell$. Compare $(AF^3+R)p+2((BC+1)Y+BS)$ to $26\cdot29^{227+256j_0}$ modulo $\ell$. The sieve excludes all $86\cdot3$ pairs. In increasing order of the listed primes, the counts of newly excluded pairs are $129,45,33,9,21,6,7,4,2,1,1$.

## Certificate and independent replay

Lean checks both numerical ceilings, all 258 modular cases, and the lift from residues to arbitrary natural $A,R,j$. The theorem `residual_excluded` assumes $0<R$, $R^3\le K$, and that the template denominator is a prime above 673. The continued-fraction reduction and the elimination of the identically zero quadratic are proved above. [Lean certificate](../lean/BenchmarkPellSevenSieve.lean)

Run `python3 scripts/benchmark_pell_periods.py` from the repository root to reproduce the ceilings and sieve. The script also computes the continued fractions independently for nonsquare $m\le150000$. It finds 276 of exact period seven, of which 71 satisfy $13^3p^4\ge U^3$, and checks the central identities on all 276. [Standard-library Python replay](../scripts/benchmark_pell_periods.py)
