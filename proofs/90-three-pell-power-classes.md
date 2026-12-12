# Three varying power classes on all fixed-length alternating Pell words

Fix $k\ge2$ and a finite set of rational primes $\Sigma$. For any nonzero integers $A,V$ put $F=1+AV$,
$$
 \sigma=A F^k+V,\qquad
 C(x)=\begin{pmatrix}x&1\\1&0\end{pmatrix},\qquad
 \begin{pmatrix}P&D\\D&C_0\end{pmatrix}
     =\prod_{j=0}^{k-1} C(AF^j) C(AF^{k-1-j}),\qquad
 T=\sigma P+2D .
$$
This is the signed polynomial construction of [Note 67](67-alternating-power-pell-words.md). For $n>1$ write $\operatorname{free}_n(x)=\prod_{\ell}\ell^{v_\ell(|x|)\bmod n}$ for nonzero integers.

**Theorem.** On any sequence of distinct pairs with $T\ne0$ supported on $\Sigma$,
$$
\begin{array}{ll}
 \operatorname{free}_d(A)\longrightarrow\infty
      &\text{for every }d>1\text{ dividing }k,\\
 \operatorname{free}_d(F)\longrightarrow\infty
      &\text{for every }d>1\text{ dividing }2k+1,\\
 \operatorname{free}_{k+1}(V)\longrightarrow\infty.&
\end{array}
\tag{1}
$$
In particular for any such choice of exponents, the three parameters eventually supply three distinct primes outside any prescribed finite set, each with valuation nonzero modulo its specified exponent. Indeed $(A,F)=(V,F)=1$ and $(A,V)\mid T$ by the matrix formula. The argument covers signed words and composite $P$, independently of any size cutoff. It is ineffective. The theorem does not show that the words themselves are finite, or that all large prime square hits must occur on these words.

For $k=4$, (1) gives the squarefree part of $A$, the cubefree part of $F$, and the fifth-power-free part of $V$. The last assertion strengthens the 25th-power-free restriction of [Note 63](63-the-period-nine-trace.md). Here $V$ is the parameter $R$ in Note 63. We use $V$ to distinguish it from the error terms.

## 1. Uniform expansions in two variables

Changing the signs of both $A,V$ changes the sign of $T$. We may suppose $A>0$ and pass to a subsequence where $F$ has constant sign and $|F|\to\infty$, since a bounded nonzero $AV$ has finitely many factorizations. Write
$$
  y=1/F,\qquad \Delta=1/(A^2 F^{k-1}),\qquad
  t^2-(1+(1-y)\Delta)t-y\Delta=0,\qquad t\to1 .
$$
Then $\lambda=A F^k t$ satisfies $\lambda^2-\sigma\lambda-F^k=0$. By the polynomial identities in [Note 67, equations (1) and (4)](67-alternating-power-pell-words.md),
$$
  E=D+P\lambda=(1+A\lambda)^k\lambda/F^k
     =A^{2k+1} F^{k^2} t(t+y\Delta)^k,\qquad
  T=E-1/E,\qquad
  T^2+4=(\sigma^2+4F^k)P^2 .
 \tag{2}
$$
These identities can also be seen by raising
$\left(\begin{smallmatrix} F+A^2F^k&A\\A F^k&1\end{smallmatrix}\right)$
to its $k$th power. By telescoping the adjacent digit matrices this power equals
$\left(\begin{smallmatrix}P&D\\D&C_0\end{smallmatrix}\right)
  \operatorname{diag}(F^k,1)$.
This matrix acts on $(\lambda/F^k,1)^{\mathsf t}$ by the scalar $(1+A\lambda)^k$, giving
$(1+A\lambda)^k=C_0+D\lambda$ and $C_0+\sigma D=F^k P$. Multiplication by $\lambda/F^k$ gives the first identity. The determinant $PC_0-D^2=1$ gives the other two.

For any fixed positive integer $d$, use the analytic branch
$$
       J_d=\bigl(t(t+y\Delta)^k\bigr)^{1/d},\qquad J_d(0,0)=1.
$$
Taylor expansion in $\Delta$, uniformly for small $y$, gives
$$
    J_d=\sum_{j=0}^m C_j(y)\Delta^j+
               \Delta^{m+1}\left(\binom{(k+1)/d}{m+1}+o(1)\right).
 \tag{3}
$$
Here $C_j\in\mathbf Q[y]$, $\deg C_j\le j$. Indeed $t=1+(1-y)\Delta+y\Delta/t$ gives this degree property recursively for $t$, and it is preserved in forming the indicated products and roots. At $y=0$, $t=1+\Delta$, proving the last coefficient. Replacing the leading branch $E$ with $T$ in the root approximation multiplies $J_d$ by $1+O(|E|^{-2})$, negligible in the truncations below. For instance, for $m\le k/2$, (2) gives $|E|^{-2}=o(|\Delta|^{m+1})$.

We use [Schlickewei’s Subspace Theorem, Bilu, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5). In each application use the coordinate forms at the finite places of $\Sigma$, and the specified independent algebraic forms at infinity. Fixed denominators may be cleared by a fixed multiplier. Primitive reduction cannot increase the product by the product formula. All heights are bounded by a fixed power of the displayed size parameter. In particular if $q=\alpha u$, with $u$ a positive integer supported on $\Sigma$ and $\alpha$ fixed real algebraic, and if $Y$ has bounded denominator and
$0<|q-Y|<|T|^{-\epsilon}$, then the two forms $X,\alpha X-Y$ on $(X,Y)=(u,Y)$ give a contradiction. Indeed their product over the tested places is $O(|q-Y|)$, and $Y/u\to\alpha$ with nonzero error excludes finitely many lines. When a fixed root of $|T|$ is used, the factorization $q=\alpha u$ comes from fixing all prime valuations modulo the root index on a subsequence. We may choose either real sign for $q$.

## 2. The classes of $A$ and $F$

Suppose $d>1$ divides $k$, write $m=k/d$, and assume $A=a h^d$ with $a>0$ fixed. Multiply $(|T|/a)^{1/d}$ by the sign of its leading approximation $h A^{2m} F^{km}$. This quantity is approximated by
$$
   Y=h\sum_{j=0}^m A^{2m-2j}F^{km-(k-1)j} C_j(1/F).
$$
Its denominator is bounded since $km-kj\ge0$. The absolute error is asymptotic to
$$
    \left|\binom{(k+1)/d}{m+1}\right|\frac{h}{A^2}|F|^{m-k+1} .
$$
The coefficient is nonzero and $m-k+1<0$ except at $k=d=2$. Thus the error gives a power saving in $|T|\asymp A^{2k+1}|F|^{k^2}$ for $k\ge3$, contradicting the preceding two-form argument.

At $k=d=2$, (3) still gives a saving if $A$ tends to infinity at any positive power of $|T|$. More directly, include the constant term $h A^{-2}C_2(0)$ in $Y$ for the other case $A=|T|^{o(1)}$. The denominator now has height $|T|^{o(1)}$, so clearing it costs only the square of a subpower factor in the two-form product. The error is $O(|T|^{o(1)}/|F|)$ by (3) continued one step. It cannot vanish for large $|F|$. Otherwise a nonzero polynomial in $F$ of bounded degree with coefficients of height $|T|^{o(1)}$ would vanish at $|F|=|T|^{1/4+o(1)}$. After clearing the coefficient denominators, the polynomial in $F$ from squaring the approximant is nonzero, because at each fixed $A\ne0$, $T$ as a polynomial of degree four in $F$ cannot be a constant times a square. From (2) the polynomial $P$ has degree two and divides $T'$ since $(P,T)=1$, whereas a square would give a further coprime divisor of degree two in $T'$. This proves the first assertion.

If $d>1$ divides $2k+1$, put $2k+1=d(2m+1)$, $k^2=dn+a$, $0<a<d$, where $(a,d)=1$. Suppose $|F|=f h^d$ with $f>0$ fixed. Choose the sign in front of $(|T|/f^a)^{1/d}$ whose leading term is $h^a A^{2m+1} F^n$. Use
$$
       Y=h^a\sum_{j=0}^m A^{2m+1-2j}F^{n-(k-1)j} C_j(1/F).
$$
The minimum exponent on expanding the coefficients is $n-km\ge0$, since $k^2/d-km=k(d-1)/(2d)\ge0$. The error has size
$$
   \asymp A^{-1}|F|^{\,k^2/d-(k-1)(m+1)}
    = A^{-1}|F|^{(k+1-(k-1)d)/(2d)} .
$$
The coefficient in (3) is nonzero because $d$ is coprime to $k+1$. The exponent is negative for every permitted $d,k$. This proves the second assertion.

## 3. The class of $V$, including the balanced case

In this section $d$ denotes the fixed multiplier of the power of $h$. Write $n=k+1,\ \gamma=1/n,\ \beta=k/n$. Suppose $V=d h^n$ with nonzero signed integer $d$ fixed, $h>0$. Use $s=AV,\ z=1/s$, and take the real root $q=(T/d)^{1/n}$ with leading term $h A^2 s^{k-1}$. It exists even when $n$ is even since then $k$ is odd and $T/d>0$ eventually. Pass to a subsequence with $q=\alpha u$ as above. Put
$$
    \nu=k-1+\gamma,\quad a=\binom{\nu}{k},\quad
      b=\binom{\nu}{k+1},\quad e=\binom{\nu}{k+2},\quad
      c=-\beta(1-\gamma/2).
$$
Then $0<a<1,\ b<0,\ 0<e<1$. Since $J_n(\Delta,0)=1+\Delta$ and $(t-1-\Delta)(t+y\Delta)=-y\Delta^2$,
$$
 J_n=1+(1+\beta y)\Delta+O(|y\Delta^2|).
$$
Consequently
$$
 \frac{q}{hA^2 s^{k-1}}=(1+z)^\nu
  +A^{-2} z^{k-1}(1+z)^\gamma
       \left(1+\frac{\beta z}{1+z}\right)
  +O(A^{-4}|z|^{2k-1}).
$$
Here $|E|^{-2}$ has also been absorbed in the remainder. The product following $A^{-2}z^{k-1}$ begins $1+z+c z^2+O(z^3)$. Define
$$
 \begin{aligned}
 H &= h A^2\sum_{j=0}^{k-1}\binom\nu j s^{k-1-j}+h,
       & r&=q-H,\\
 Q &= h^k q,\qquad W=h^k H+a A/d,
       & t_*&=Q-W .
 \end{aligned}
$$
Then $H,W$ have bounded denominators and
$$
 \begin{aligned}
 h^k r &= a A/d+t_*,\\
 t_* &= \frac{1}{dA}+\frac b{d^2 h^n}+
             \frac c{d^2 A^2 h^n}+\frac e{d^3 A h^{2n}}
             +O(A^{-3}h^{-n}+A^{-2}h^{-3n}).
 \end{aligned}
 \tag{4}
$$
The last error uses $k\ge2$, since the displayed error in the previous expansion contributes $O(A^{-k-2}h^{-(k-1)n})$. Importantly
$$
           c-e/b=-(2-\gamma)(k^2-2)/(2(k+1)(k+2))\ne0 .
$$

Let $M=\max(A,h)$, and pass to a subsequence with both logarithms divided by $\log M$ convergent. If $h=M^{o(1)}$, use
$$
    X=h^{k+n}u,\qquad Y=h^{k+n}H+aAh^n/d+b/d^2 .
$$
Equation (4) gives
$$
  \alpha X-Y=\frac{h^n}{d A}+\frac{c}{d^2 A^2}
                   +\frac e{d^3 A h^n}+O(A^{-3}+A^{-2}h^{-2n})
              \asymp h^n/A
$$
in absolute value. The third term has the same sign as the first with ratio $e/(d^2 h^{2n})<1$ and the remaining terms are smaller by a power of $A$. The two-form product is $O(h^{k+2n}/A)=M^{-1+o(1)}$, impossible by the same nonzero slope argument.

We may now take $h$ growing at a positive power of $M$, and put $\rho=\lim\log A/\log h$.

* If $\rho<k$, use $X=u,\ Y=H$. The product is $O(|r|)=O(A/h^k)$, and $r\sim(a A+A^{-1})/(d h^k)$ is nonzero.
* If $\rho>k$, use $X=h^k u,\ Y=W$. The product is $O(h^k |t_*|)=O(h^k/A+1/h)$. A zero $t_*$ on an infinite subsequence would imply $d h^n+bA=0$ eventually, by multiplying (4) by $d^2 A h^n$ and using the fixed denominator. Indeed the remaining terms are $O(1/A+1/h^n)$, which tends to zero. Substituting $d h^n=-bA$ into the next terms leaves $0=(c-e/b)/A+o(1/A)$, impossible.

Both cases contradict the two-form argument. Finally suppose $\rho=k$, so $A=h^{k+o(1)}$. Put $w=2k^2+k$. Then
$$
       |q|=h^{w+o(1)},\quad |Q|=h^{w+k+o(1)},\quad
        |r|=h^{o(1)},\quad |t_*|=h^{-k+o(1)} .
$$
By (4),
$$
         h^k r t_*-a/d^2=\frac{a b A}{d^3 h^n}
                            +o(h^{-1-\frac12}) ,
 \tag{5}
$$
since all the other terms are $O(h^{-2k+o(1)})$. Its absolute value is $h^{-1+o(1)}$.

Use $v=h^k u$ and the seven rational coordinates
$$
       (u v^2,\ u vW,\ u W^2,\ H v^2,\ H vW,\ H W^2,\ u).
$$
The infinite forms have values
$$
   q Q^2,\quad q Q t_*,\quad q t_*^2,\quad r Q^2,\quad
          r Q t_*-(a/d^2)q,\quad r t_*^2,\quad q .
$$
They are independent. The first six before the subtraction result from the invertible substitutions $(u,H)\mapsto(q,q-H)$, $(v,W)\mapsto(Q,Q-W)$ on polynomials homogeneous of bidegree $(1,2)$. The last form is a nonzero multiple of the seventh coordinate, and the extra subtraction is an invertible row operation. Moving this last coordinate and its form to the front gives a triangular matrix of determinant $-\alpha^{10}$. By (5) the limiting exponents to base $h$ are
$$
        3w+2k,\quad 2w,\quad w-2k,\quad 2w+2k,\quad
                  w-1,\quad -2k,\quad w.
$$
They are pairwise distinct and sum to $10w-1$. The finite coordinate forms contribute $O(u^{-10})=h^{-10w+o(1)}$, by counting the total multiplicity $3+2+1+2+1+0+1=10$ of $u$ in the original coordinates and clearing fixed denominators. The Subspace Theorem now gives finitely many proper linear subspaces. A nontrivial fixed relation on infinitely many rows is impossible by the distinct exponents of the transformed forms. This proves the last assertion of (1).

## 4. Checks and scope

For $k=4$ the expansion gives $\nu=16/5$, $a=44/625$, $b=-176/15625$, $c=-18/25$, $e=264/78125$ and $c-e/b=-21/50$. In the balanced case the seven exponents before reordering are $116,72,28,80,35,-8,36$. Their sum is 359 against a finite-place saving of 360.

The [root identities](../lean/SupportedTraceRoots.lean) include the normalized quadratic equation’s error identity, the large root factorization for the actual digit product, $E^2-TE=1$ and the strict residual sign. The [seven-form calculation](../lean/SupportedTraceTensor.lean) gives the determinant, the seven evaluations, the cancellation identity, the exact product of the original coordinates and the strict exponent comparisons. Taylor asymptotics and the application of the Subspace Theorem are written proofs.

[Exact controls](../scripts/supported_trace_roots.py) compare powers of rational interval endpoints at $2\le k\le12$ for all three classes. The 46 first-digit, 34 common-base and 264 last-parameter tests include 88 balanced products. Five further inputs set $d h^n+bA$ exactly to zero and check the sign of the surviving term.
