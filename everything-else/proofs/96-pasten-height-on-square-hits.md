# Height costs in Pasten's determinant at a dominant square

Use the notation of [Pasten, *A bound related to the abc conjecture*, §§2–3, especially Lemma 3.1](https://arxiv.org/pdf/2612.02284#page=3). We test the choice $z=V$ for an integral nonsquare $V>1$ with $Q^q\mid V-1$, $Q,q\ge2$ integers. Assume a prime $p$ satisfies $v_p(V)=2$. Set
$$
   P=\log Q,\quad L=(\log V)/q\ge P,\quad
   \lambda=\frac{2\log p}{\log V},\quad \mu=1-\lambda .
$$
For the benchmark $U=13\cdot29^b$, $V=U^2+1$, $p^2\mid V$, $p^4\ge29^{3b}$, one has $v_p(V)=2$ for large $b$ since $p^3>V$. Then $\lambda\ge3/4-o(1)$. Here $Q^q$ divides $U^2$, not $V$.

Let $m\ge2$ be the number of auxiliary coordinates, $D=(m+1)q$, $K=(m+2)q$. For any lifts $v_i\equiv i\bmod m$, $0\le i<m$, put
$$
 S=\{(x,y)\in\mathbf Z\times\mathbf Z_{\ge0}^m:
        |y|\le K,\quad 0\le mqx+v\cdot y<K+mq\}.
$$
Here $|y|=\sum y_i$. This is precisely the union of the original set and its unit translate since the intervals overlap. Take nonzero rational $Q$-units $w_i$ and positive integral $Q$-units $\rho_i,\rho_\ast\le e^\tau$ satisfying $f_i=w_i\rho_i/\rho_\ast\equiv1\bmod Q$. A rational $Q$-unit has reduced numerator and denominator prime to $Q$. Define
$$
       \psi_w(x,y)=V^x w^y,\qquad
       h_S(\psi_w)=\sum_\nu\log\max_{s\in S}|\psi_w(s)|_\nu
$$
with the ordinary rational product-formula normalization.

**Results.** All estimates are uniform in the lifts, multipliers and corrections.

* For every $q$ and $\lambda\ge1/2$ one has
$$
   \frac{h_S(\psi_w)}K-\frac{P-\tau}{2}
         \ge \left(\frac{\lambda}{2}-\frac14\right)P-\frac{\log2}{4}.
$$
Thus the height term alone exceeds the left side in Pasten's Lemma 3.1 by at least $(1/8-o(1))P-O(1)$ on a benchmark hit.
* The stronger inequality
$$
                  h_S(\psi_w)+K\tau\ \ge\ K(P-\log2)                 \tag{F}
$$
holds for $q=2$ if $\mu\le1/2$, and for odd $q\ge3$ if $\mu\le1/q$. This includes steps two and three on every sufficiently large benchmark hit.
* For every odd $q\ge3$ with $\mu\le1/3$, (F) holds with a possible loss of $(K/q)\log C$ on the right, where $C^2$ is the largest square dividing $V/\operatorname{rad}(V)$. In particular the loss is zero for a cubefree cofactor $V/p^2$.

These statements concern the specific height upper bound for determinant entries. They leave open changes to the determinant, the height accounting or the principal argument.

## 1. End intervals and the estimate for all steps

For $y=K e_i$ write
$$
  k_i=v_p(w_i),\quad \chi_i=w_i V^{-k_i/2},\quad X=x+Kk_i/2,\quad
  E(j)=\left\lceil(m+2)j/m\right\rceil .
$$
The values are $V^X\chi_i^K$ and each $\chi_i$ has zero $p$-valuation, using half the logarithm of the rational square. The variable $X$ runs by steps of one from $E(-v_i)+Kk_i/2$ to $E(1-v_i)+Kk_i/2$, inclusive. Indeed the half-open interval for $x$ is $[-(m+2)v_i/m, (m+2)(1-v_i)/m+1)$.

Take the closed real intervals between these endpoints, divide positions by $m+2$ and translate their smallest left endpoint to zero. At an endpoint $s$ the local log of the column divided by $K$, up to a common vector with sum zero, is
$$
                 \log|\chi_i|_\nu+s\,\log|V|_\nu/q .
$$
The maximum at every place bounds the same expression at **every real point of the interval** by linearity. Such points need not correspond to actual columns. The intervals tile the circle modulo one after subtracting $qk_i/2$ from each interval. This follows from $E(j+m)=E(j)+m+2$ and the complete residue system $-v_i\bmod m$. For even $q$ no shift is needed. For odd $q$ the intervals of odd $k_i$ shift by $1/2$ modulo one.

Let $T$ be the largest right endpoint. If $T\ge1$, the height of the two extreme columns divided by $K$ is at least $\lambda L$ from the $p$-valuation of their ratio. This always occurs for even $q$. Suppose $T<1$. Every point $r\in(\max(T,1/2),1)$ of the circle must be covered by an odd interval originally at $r-1/2$. The point $r-1/2$ must itself be covered by an even interval, since there are no original intervals at $r$. Taking the limit as $r\to1$ gives intervals of both parities at $s=1/2$.

Take such an opposite-parity pair $i,j$. Their ratio in the local expressions at $s=1/2$ is $\chi_i/\chi_j$. Its square, multiplied by $(\rho_i/\rho_j)^2$, is a rational number congruent to 1 modulo $Q$, different from 1 because $V$ is nonsquare. Thus its corrected height is at least $P-\log2$ by the difference of the reduced numerator and denominator. Adjoining the position zero increases the local maximum at $p$ by $\lambda L/2$. It follows that
$$
   h_S(\psi_w)/K\ \ge\ \lambda L/2+
                  \tfrac12\max(0,P-2\tau-\log2).
$$
Minimizing after subtracting $(P-\tau)/2$ proves the first result in this case. In the case $T\ge1$ it follows directly from $\lambda\ge1/2$.

For (F) we can work with $f_i$ in place of $w_i$, since $h_S(\psi_f)\le h_S(\psi_w)+K\tau$ by multiplying entrywise by $\rho_\ast^{K-|y|}\rho^y$, a positive integral vector with entries at most $e^{K\tau}$. Recompute all $k_i,\chi_i$ and positions using $f_i$ from now on. Write $H=h_S(\psi_f)/K$. For any nonzero real $y$ with rational square let $h(y)=h(y^2)/2$ be its height, with $h(r)$ for rational $r$ the log of the larger of the absolute reduced numerator and denominator.

## 2. Step two

Take $q=2$, $\mu\le1/2$.

Suppose $n,d$ are coprime nonzero integers with $n\equiv d\bmod Q$, and $\gcd(d,Q)=1$. Set $G=\gcd(n^2,V)$. Then
$$
                       Q^2 G\le 4 V |nd| .                         \tag{2.2}
$$
For $|n|<|d|$ use $G\le n^2$, and for $|n|>V|d|$ use $G\le V$. In the middle range set
$$
                P=V(2nd-d^2)-n^2=(V-1)(2nd-d^2)-(n-d)^2.
$$
This is divisible by $Q^2$ and $G$, which are coprime. It is nonzero, since a zero requires $(n-Vd)^2=V(V-1)d^2$ and $V(V-1)$ lies strictly between consecutive squares. Finally $|P|\le2V|nd|+Vd^2+n^2\le4V|nd|$.

For a real nonzero $y$ with rational square put $h(y)=\tfrac12 h(y^2)$ and $\Delta=\log|y|$. For $y=n/(d\sqrt V)$ the identity
$$
            h(y)=\tfrac12(\log |nd|+L-\log G+|\Delta|)
$$
and (2.2) give
$$
                  h(y)\ \ge\ \log Q-\log2-L/2+|\Delta|/2.         \tag{2.3}
$$
For a rational $y\equiv1\bmod Q$ with $y\ne1$, the ordinary bound is $h(y)\ge\log Q-\log2$, by the difference of the reduced numerator and denominator.

### The last transition

At $y=K e_i$ in the indexing set write
$$
 k_i=v_p(f_i),\quad \chi_i=f_i V^{-k_i/2},\quad
 \ell_i=m k_i-v_i,\quad X=x+(m+2)k_i .
$$
The values are $V^X\chi_i^K$, and each $\chi_i$ has zero $p$-valuation in the half-valuation convention. For fixed $i$ the integer $X$ runs from $E(\ell_i)$ to $E(\ell_i+1)$ inclusive, where
$$
                 E(j)=\left\lceil(m+2)j/m\right\rceil .
$$
In fact the exact half-open real interval is $[(m+2)\ell_i/m,(m+2)(\ell_i+1)/m+1)$. Since $\ell_i$ form a complete system modulo $m$, these closed integer intervals have disjoint interiors and the sum of their lengths is $m+2$ by periodicity of $E(j+1)-E(j)$.

Subtract the smallest $X$ from all, a projective scaling, and divide the endpoint coordinates by $m+2$. Thus the leftmost normalized endpoint is zero, the rightmost is $T\ge1$, and the total length of the intervals is one. At any endpoint $s$ the column, in local logarithms divided by $K$, is
$$
                       \log|\chi_i|_\nu+s\log|\sqrt V|_\nu ,
$$
using half the log of the rational square. Order by position. Take the final run of intervals with the same $|\chi_i|$ as at $T$ and let $a$ be its left endpoint. If there is a preceding interval let $t$ be its right endpoint, so $0\le t\le a\le T$ and
$$
                             T\ge 1+a-t .                         \tag{2.4}
$$
Write $H=h_S(\psi_f)/K$. Just the two endpoints $a,T$ have height $(T-a)L$ after division by $K$. Adjoining the column at 0 adds at least $a\lambda L$ at $p$ alone. Thus $H\ge(T-\mu a)L$. If there is no preceding interval this proves (F).

Otherwise take $\chi$ of the final run, $\chi'$ of the preceding interval, and put $y=\chi/\chi'$, $\Delta=\log|y|$. Scale by $(\chi')^{-K}$. At infinity take the two endpoints $T,t$, giving $\max(\Delta+TL,tL)$. At the finite places other than $p$ use the endpoints $a,t$. Their maxima are at least $\max(0,\log|y|_\nu)+a\log|\sqrt V|_\nu$, since $t\le a$ and $V$ is integral. At $p$ take the column at zero. Summing gives
$$
 H\ge h(y)+\max(\Delta+TL,tL)-\max(\Delta,0)-\mu a L .              \tag{2.5}
$$
If the associated $k_i$ have the same parity, $y$ is rational, $y\ne1$ and $y\equiv1\bmod Q$. Thus $H\ge\log Q-\log2+(t-\mu a)L$. If $t<\mu a$, (2.4) gives $T\ge1+\mu a$ since $\mu\le1/2$, and the earlier bound on $H$ suffices instead.

With opposite parities $y=n/(d\sqrt V)$ for a reduced rational $n/d\equiv1\bmod Q$. Insert (2.3) in (2.5) and use
$$
           \max(\Delta+TL,tL)\ge \tfrac12(\Delta+(T+t)L),
        \qquad \max(\Delta,0)=\tfrac12(\Delta+|\Delta|).
$$
This gives $H\ge\log Q-\log2+((T+t-1)/2-\mu a)L\ge\log Q-\log2$ by (2.4). This proves (F) at step two.

## 3. Odd steps

Take odd $q\ge3$ and $\mu\le1/q$. We may take $Q>2$ because $P-\log2=0$ at $Q=2$.

For a nonzero reduced rational $n/d\equiv1\bmod Q$ write
$y=n/(d\sqrt V)$, $\Delta=\log|y|$, and $h(y)=h(y^2)/2$. Then
$$
            h(y)\ \ge\ P-\log2-\frac L2+\frac{|\Delta|}{q}.       \tag{3.2}
$$
We may replace $y$ by $1/y$, since $Vd/n\equiv1\bmod Q$, and assume $\Delta\le0$. If $|n|<|d|$, then $h(y)\ge|\Delta|>qL/2$, which suffices. Otherwise $|d|\le|n|\le |d|\sqrt V$. Put $G=\gcd(n^2,V)$ and
$$
             (n-d\sqrt V)^q=A+B\sqrt V,\qquad A,B\in\mathbf Z .
$$
Then $Q^q\mid A+B$, by replacing the even powers of $\sqrt V$ with 1 modulo $Q^q$ and using $(n-d)^q\equiv0\bmod Q^q$. Every term of $A+B$ is divisible by $G^{(q-1)/2}$. The two divisors are coprime. Also $A+B\ne0$. Otherwise
$$
        \left(\frac{n/d-\sqrt V}{n/d+\sqrt V}\right)^q
                          =\frac{1-\sqrt V}{1+\sqrt V}.
$$
The right side lies in $(-1,0)$, and its unique real $q$-th root is strictly smaller. This forces $0<n/d<1$. Yet $(A+B)/d^q$ is the value of a monic integer polynomial at $n/d$, which cannot vanish there.

The binomial expansion and the size range give
$$
 Q^q G^{(q-1)/2}\ \le\ |A+B|
 \ \le\ 2^q |n|\,|d|^{q-1} V^{(q-1)/2}.
$$
Indeed every term of $A$ contains $n$, and the terms of $B$ have lost one factor $\sqrt V$, with $|d|\le|n|$. Use
$h(y)=\tfrac12\log(d^2 V/G)$ and $|n|=|d|\sqrt V e^{-|\Delta|}$. Rearranging yields
$$
 h(y)\ge P-\log2-\frac{\log G}{2q}+\frac{|\Delta|}{q}.
$$
This implies (3.2).

### Intervals of opposite parity

Assume $H<P-\log2$. Within either parity, call intervals of equal $|\chi|$ a single class. Ratios in one parity, after any necessary relabeling, are rational and congruent to 1 modulo $Q$. Distinct classes of that parity therefore have ratio of height at least $P-\log2$. A ratio between the two parities has the shape used in (3.2).

For two classes of spans $[a,T]$ and $[b,t]$, $T\ge t$, take their rightmost endpoints at infinity, their leftmost endpoints at finite places except $p$, and position zero at $p$. Writing $y=\chi/\chi'$, $\Delta=\log|y|$, this gives
$$
 H\ge h(y)+\max(\Delta+TL,tL)-\max(\Delta,0)
                      -\mu L\max(a,b).                              \tag{3.3}
$$
Indeed divide all local entries by $\chi'$, which has sum of logarithms zero. At each finite place other than $p$ the maximum is at least
$\max(0,\log|y|_\nu)+\max(a,b)\log|V|_\nu/q$. Summing those negative translations costs $\mu L\max(a,b)$. For a single class of span $[a,T]$ the same reasoning gives $H\ge (T-\mu a)L$.

Take the class containing the rightmost endpoint $T$ of one parity, with span $[a,T]$. Every interval $[u,v]$ of that parity outside this class must have $v<\mu a$. Otherwise (3.3) and $\max(\Delta+TL,vL)-\max(\Delta,0)\ge vL$ give $H\ge P-\log2$, since $v\ge u\ge\mu u$. Also
$$
       T<1+\mu a,\qquad T<1/(1-\mu),\qquad \mu a<1/2 .
$$
Here the last inequality uses $\mu\le1/q\le1/3$. All intervals of that parity lie in $[0,\mu a]\cup[a,T]$, of total length at most $\mu a+T-a<1$. Both parities must therefore occur.

Write $[b,t]$ for the corresponding class of the other parity, ordering the two so $T\ge t$. We claim
$$
                t\ge\frac12+\min(a,1/2),\qquad
                T\ge\frac12+\min(b,1/2).                           \tag{3.4}
$$
To see the first inequality, use the common rotation that leaves the first parity unshifted. For $a>0$, the arc $(\mu a,\min(a,1/2))$ cannot be covered by that parity, even after wraparound, since $T<1+\mu a$. The other parity must cover it from positions shifted by $1/2$. Letting the point approach the right endpoint proves the first inequality. For $a=0$ use the gap just below 1 since $T<1$. Rotate the circle by $1/2$ to prove the second inequality.

Finally,
$$
           (1-1/q)t+T/q-\frac12\ \ge\ \mu\max(a,b).
$$
If $a\ge b$, the bound on $t$ in (3.4) and $\mu a<1/2$ suffice. For $b>a,\ b\le1/2$, use $t\ge1/2$ and $T\ge1/2+b$. For $b>a,\ b>1/2$, use $t\ge b,\ T\ge1$, giving at least $b/q$ as $q\ge2$. For these two classes, (3.2) and (3.3) now give $H\ge P-\log2$, because
$$
 \frac{|\Delta|}{q}+\max(\Delta+TL,tL)-\max(\Delta,0)
                          \ \ge\ ((1-1/q)t+T/q)L .
$$
This contradiction proves (F).

### When the cofactor condition is absent

The same geometry remains valid for $\mu\le1/3$, giving when $q\mu>1$ a possible deficit from (F) of at most
$$
                \frac12(\mu-1/q)KL .
$$
Indeed the only doubtful case in the last scalar comparison has $b>a$. The deficit is greatest at $b=1/2$, using (3.4) on either side. A further improvement uses the exact finite valuations in (3.3). For $a<b$ let $A$ be the reduced numerator of $y^2$ for the first class over the second. Only the primes dividing $A$ can need the more expensive endpoint $b$. Thus the cost $\mu\max(a,b)$ may be replaced by
$$
 \mu a+(b-a)\frac{\sum_{r\mid\gcd(A,V),\ r\ne p} v_r(V)\log r}{\log V}.
$$
This gives (F) whenever this last prime mass is at most $1/q$, by the same comparisons and $\mu\le1/3$. No estimate giving that condition for all larger odd steps has been proved here.

### A second mixed inequality and the cubefree case

In fact (F) holds for **every odd step** under $\mu\le1/3$ and a cubefree cofactor $V/p^2$. For an arbitrary cofactor and $\mu\le1/3$, set
$$
      C=\prod_{r\mid V} r^{\lfloor(v_r(V)-1)/2\rfloor}.
$$
The following bound holds without a condition on the size of $q$:
$$
           h_S(\psi_w)+K\tau\ \ge\
                 K\left(P-\log2-\frac{\log C}{q}\right).            \tag{3.5}
$$
Here $C$ is the largest integer with $C^2\mid V/\operatorname{rad}V$. In particular only primes of multiplicity at least three cause a loss. The sharper of this inequality and the preceding estimates may be used.

For $|y|\le1$, keep the notation of (3.2) and consider $A+VB$ instead. It is still divisible by $Q^q$, and is nonzero. A zero would imply
$$
       ((n/d-\sqrt V)/(n/d+\sqrt V))^q=(\sqrt V-1)/(\sqrt V+1)>0,
$$
whereas the left side is negative since $V$ is nonsquare and $|n/d|\le\sqrt V$. Put $g=\gcd(n,V)$. Every term of $A$ is divisible by $n G^{(q-1)/2}$ and every term of $VB$ by $V G^{(q-1)/2}$. Consequently
$$
       Q^q G^{(q-1)/2}g\le |A+VB|
                          \le 2^q |d|^q V^{(q+1)/2}.
$$
This gives
$$
        h(y)\ge P-\log2-L/2+\frac{\log g-\tfrac12\log G}{q}.          \tag{3.6}
$$
Write $A'=n^2/G$ for the reduced numerator of $y^2$, and define
$$
         \mu_A=\frac1{\log V}\sum_{r\mid\gcd(A',V),\ r\ne p}
                                    v_r(V)\log r .
$$
At a prime $r\mid A'$ of multiplicity $e=v_r(V)\ge1$ one has $v_r n>e/2$, so
$$
 v_r(g)-\tfrac12v_r(G)
     =\min(v_r n,e)-e/2
     \ \ge\ e/2-\lfloor(e-1)/2\rfloor.
$$
At all other primes the difference is nonnegative. Thus the gain in (3.6) is at least $\mu_A L/2-(\log C)/q$.

Use the two parity classes and (3.4). If $a\ge b$, or if $\Delta\ge0$, the estimate (3.3) already suffices with $h(y)\ge P-\log2-L/2$. Indeed in the first case $t-1/2\ge\min(a,1/2)\ge\mu a$, and in the second case the same assertion with $T,b$ handles $b>a$. Otherwise $a<b,\ \Delta<0$. Refine (3.3) as above, charging the later finite endpoint $b$ only at the primes counted by $\mu_A$. Substituting (3.6) now reduces (3.5) to
$$
             t-\tfrac12\ \ge\ \mu a+\mu_A(b-a-\tfrac12).
$$
For $b-a\le1/2$ this follows from (3.4). For $b-a>1/2$ use $t\ge b$ and $0\le\mu_A\le\mu\le1$. This proves (3.5).

## 4. Consequence for the determinant

At the last comparison in the proof of [Lemma 3.1, pp. 3–4](https://arxiv.org/pdf/2612.02284#page=3), the comparison per auxiliary row of index $\beta$ is
$$
             (D-|\beta|)(P-\tau)
                    \ \le\ h_S(\psi_w)+q\tau
                              +\text{determinant error}
$$
on average. For $0\le\tau\le P$, wherever (F) holds,
$$
  h_S(\psi_w)+q\tau\ \ge\ D(P-\tau)+qP-K\log2 .
$$
Thus even keeping just the row of order zero leaves a possible gain of at most $K\log2$ before the error. For $Q\ge 2^{m+2}$ there is no gain at all. The conclusion applies to changes of auxiliary row counts and orders that use this same height majorant and charge. A smaller actual determinant, extra divisibility, or a switch to the argument $z=-U^2$ and $Q=p$ would require separate analysis.

## Verification

* [TwistedHalfHeight](../lean/TwistedHalfHeight.lean) checks the integer inequality (2.2), the logarithmic rearrangement, periodic endpoint widths and the two final real-variable implications conditional on the displayed bounds.
* [OddStepHeight](../lean/OddStepHeight.lean) checks both polynomial congruences, the divisibility from $G$ and $g$, the local multiplicity gain and the scalar inequalities used in the two odd-step estimates. The interval coverage and the height arguments connecting those steps are written proofs.
* The [all-step test](../scripts/pasten_square_obstruction.py) uses a separate integer-endpoint calculation. The [step-two test](../scripts/twisted_half_height.py) checks 345,508 arithmetic instances and 2,100 grids including rational multipliers of either sign. The [odd-step test](../scripts/pasten_odd_full.py) checks 27,017 polynomial instances, 3,750 grids including 2,191 with both parities, and 107,352 scalar tuples. The numerical tests are exact and finite.
