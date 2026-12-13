# Two norms and one elliptic denominator

Put $F=u^2+v^2$, $V=u^2+2v^2$, $M=FV$ and $J=\operatorname{rad}(uv)$ for coprime positive integers $u,v$. Here $\operatorname{rad}(n)$ is the product of the distinct primes in $n$. Write $E(n)=n/\operatorname{rad}(n)$. All constants below are uniform in the integer inputs, with an arbitrary positive exponent loss $\epsilon$.

## 1. Removing the hypotenuse from the radical

**Theorem.** Each of the following assertions, by itself, is equivalent to integer abc.

1. $E(M)\ll_\epsilon J F^\epsilon$.
2. $E(F)\ll_\epsilon J F^\epsilon$.
3. For every $h^2\mid M$, one has $h\ll_\epsilon J F^\epsilon$.
4. For every $h^2\mid F$, one has $h\ll_\epsilon J F^\epsilon$.
5. For $F=h^2$ one has $h\ll_\epsilon J F^\epsilon$. It suffices to take $u$ odd and $v$ even.

The last test uses just the two legs of a primitive right triangle. The last three bounds can be tested using the largest possible $h$. For example, with $D=\operatorname{sf}(M)$ the product of the odd-valuation primes of $M$, the third is equivalent to
$$
                         F\ll_\epsilon J\sqrt D\, F^\epsilon
$$
because $F^2\le M\le 2F^2$. The [complete Lean proof of the five equivalences](../lean/TwoNorms.lean) works over the positive natural-number form of abc. The [signed form](../lean/Iut/Abc/Classical.lean) is equivalent.

For the forward implication use the primitive sum
$$
                      v^4+u^2 V=F^2 .
$$
Its radical $R$ divides $J\operatorname{rad}(M)$ and $R\le F^6$. Indeed each prime divides $uvM$, and all three terms are at most $F^2$. Thus abc with exponent loss $\epsilon/6$ gives
$$
               M\le 2 F^2\ll_\epsilon R F^\epsilon
                                  \le J\operatorname{rad}(M) F^\epsilon .
$$
The second assertion follows since $E(F)\le E(M)$. If $h^2\mid n$ then $h\operatorname{rad}(n)\le n$, proving both square-divisor assertions. Each implies the leg test.

Conversely, take $a+b=c$ with $a,b$ coprime and positive. Exchange them to make $b$ odd. Then $c,a$ are coprime and have opposite parity. Set
$$
             u=c^2-a^2=b(c+a),\qquad v=2ca,\qquad h=c^2+a^2.
$$
This gives a primitive triangle with the specified parity. Here
$$
   c^2\le h\le c^3,\qquad
   J=\operatorname{rad}(2(c+a)abc)\le4c\operatorname{rad}(abc).
$$
The leg test with $\delta=\epsilon/(6(1+\epsilon))$ therefore gives
$c^{1-6\delta}\ll_\epsilon\operatorname{rad}(abc)$. Raising to $1+\epsilon$ proves abc. In comparison with [Note 2](02-pythagorean-and-doubled-triangles.md), the hypothesis discards the entire radical of the hypotenuse and asks for one power of its size.

## 2. A single denominator on quadratic twists

Take a positive integer $D$, which need not be squarefree, and the curve
$$
                       D y^2=x(x^2-6x+1).
$$
Use positive integers $A,t$ of opposite parity with $\gcd(A,t)=1$, $A>t^2$. Require
$$
      G=A^2-6At^2+t^4>0,\qquad A G=D k^2
$$
for an integer $k$. These give $x=A/t^2,\ y=k/t^3$. The interval for $x$ is $x>3+2\sqrt2$. For fixed $A,t$, the smallest allowed $D$ is $\operatorname{sf}(A G)$.

**Theorem.** Integer abc is equivalent to the following single estimate on all these points:
$$
           \boxed{\quad A\ll_\epsilon D\,\operatorname{rad}(t)^2 A^\epsilon .\quad}        \tag{1}
$$
In the reverse implication it suffices to test $G$ a square. See the [Lean proof](../lean/OneDenominator.lean), in particular the explicit chart in the proof of the reverse implication.

Write $B=t^2$. The identity
$$
               (A+B)^2G+16 A^2 B^2=(A-B)^4                         \tag{2}
$$
gives a primitive abc triple. Indeed $A-B$ is odd and coprime to $AB$. Also $A>2B$ by $A>B$ and $G>0$. If $R$ is the radical of (2), then
$$
   R\le 2\operatorname{rad}(t)(A+B)(A-B)\operatorname{rad}(AG),
           \qquad R\le A^{12}.
$$
Both $A+B$ and $A-B$ are included. Since $\operatorname{rad}(AG)\le D k$ for $k\ge0$ and $G\le A^2$, this gives
$$
                      R^2\le4\operatorname{rad}(t)^2 D A^7.
$$
Now $A^4\le16(A-B)^4\ll_\epsilon R^{1+\epsilon/24}$. Square this and divide by $A^7$ to get (1).

In the other direction start from a primitive right triangle $F=z^2$ with $u$ odd and $v$ even. Use
$$
        A=FV,\quad t=uv,\quad D=V,\quad k=z\,|u^4-2v^4|.
$$
Then
$$
        G=(A-3t^2)^2-8t^4=(u^4-2v^4)^2>0.
$$
The parity and gcd conditions follow directly. Dividing (1) by $V$ gives $z^2\ll_\delta J^2 A^\delta$ and $A\le F^3$, so $\delta=2\epsilon/3$ gives the leg test. More generally, whenever $u$ is odd, $v$ has either parity and $FV=D z^2$, these same $A,t,k$ give a point on the stated chart.

There is also a direct connection with [row 21](15-integer-abc-and-finite-exceptions.md). For primitive odd $r>s>0$ put $u=rs$, $v=(r^2-s^2)/2$. Then
$$
    F=\frac{(r^2+s^2)^2}4,\qquad V=\frac{r^4+s^4}{2},\qquad
    t=\frac{rs(r^2-s^2)}2 .
$$
Here $v$ is divisible by 4, so $\operatorname{rad}(t)=\operatorname{rad}(rs(r-s)(r+s))$ including at 2. Taking the smallest $D$ in (1) gives $D=\operatorname{sf}(r^4+s^4)/2$. Indeed $F,G$ are squares, $V$ is odd and $r^4+s^4\equiv2\bmod16$. As $A\asymp r^8$, (1) on these points has the scale of that row.

## 3. The threshold on the benchmark

Set $x=29^b$, $u=13x$, $v=1$, $F=169x^2+1$. Suppose $F=m p^2$ with $p^4\ge x^3$. Here $p$ may be composite. In (1) use
$$
      t=13x,\quad A=F(F+1),\quad G=(u^4-2)^2,\quad
      D=m(F+1),\quad k=p\,|u^4-2|.
$$
Now $A$ is even, $t$ is odd, $\operatorname{rad}(t)\le377$ and **$A/D=p^2$ exactly**. On this slice even the following fixed exponent bound would suffice:
$$
                        A\ll D A^\alpha,\qquad 0\le\alpha<3/8 .     \tag{3}
$$
Indeed $x^{3/2}\le p^2\ll A^\alpha\ll x^{4\alpha}$ bounds $b$. The same calculation gives no contradiction at equality. Equivalently a bound $p\ll F^\alpha$ with $\alpha<3/8$ works directly. The [Lean threshold](../lean/TwoNormsBenchmark.lean) treats all nonnegative $b$. The [elliptic specialization](../lean/DenominatorBenchmark.lean) deduces finiteness assuming (3) for the chart with $\operatorname{rad}(t)\le377$.

For example, $b=3$ gives $u=317057$, $F=100525141250=160840226\cdot25^2$. This exercises the calculation with a nontrivial square divisor below the size cutoff and outside the benchmark progression. The strict comparison in (3) is a requirement on an **upper bound**. The [integer abc proof](00-effective-abc.md) now supplies (1) and therefore (3) for every positive $\alpha$ in this interval, using $\operatorname{rad}(t)\le377$. The case $\alpha=0$ does not follow from this argument.

The [integer replay](../scripts/two_norms.py) checks 3,931 coprime pairs, 1,965 primitive sums, 1,429 outer charts including nonsquare $G$, and the identities at $b=227,483,739,995$. The finite controls check arithmetic only.
