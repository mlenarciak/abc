# An effective gap for primitive norms on the Pell family

Let $m>1$ be a nonsquare integer and let $\varepsilon=U+g\sqrt m>1$ with $U,g$ positive integers and $U^2-mg^2=-1$. Assume $\varepsilon$ generates the units of the **maximal order** modulo sign. This holds for every $U=13^a29^b$ and every $g^2\mid U^2+1$ by [Note 12](12-supported-pell-units.md). The order $\mathbf Z[\sqrt m]$ in which we take norms can be smaller.

**Theorem.** For coprime integers $u,w$ put $A=|u^2-mw^2|$. If $1<A<m$, for every positive integer $n$ we have
$$
                  m^{2n+1}\le\varepsilon^2 A^{2n(n+1)}.                  \tag{1}
$$
In fact, for any $d>0$ with $d\mid u$ and $d^2\mid m$,
$$
            (m/d^2)^{2n+1}\le\varepsilon^2 (A/d^2)^{2n(n+1)}.          \tag{2}
$$
No limiting argument or unspecified cutoff occurs in these inequalities. In particular with $R=\log\varepsilon$, $s=\log m/(2R)$ and $n=\lfloor1/s\rfloor$,
$$
 \frac{\log A}{R}\ge
 \frac{(2n+1)s-1}{n(n+1)}
 =s^2+\left(\frac1n-s\right)\left(s-\frac1{n+1}\right).
                                                                    \tag{3}
$$
Thus $\log A\ge(\log m)^2/(4R)$. The extra term in (3) is positive between consecutive reciprocal endpoints.

Regulator bounds from small principal ideals have a long history. See [Reiter, Theorem 1.7, pp. 756–757](https://ir.library.osaka-u.ac.jp/repo/ouka/all/7183/ojm22_04_07.pdf#page=3) and [Bernardini, Theorem 3 and the ensuing discussion](https://link.springer.com/article/10.1007/s00605-026-02202-5). Here we give a direct argument for one primitive norm, keeping the dependence on the order and the full sequence of integer exponents.

## 1. No power returns to a rational number

Let $\alpha=u+w\sqrt m$. Suppose that $\alpha^k\varepsilon^{-j}$ is rational for $k\ge1$ and $j\in\mathbf Z$. Then
$$
       (\alpha/\bar\alpha)^k=(\varepsilon/\bar\varepsilon)^j .
$$
Both $\alpha/\bar\alpha$ and its inverse are algebraic integers, since their $k$th powers are units. Their norms are one. As $\varepsilon$ has norm minus one, $\alpha/\bar\alpha=\pm\varepsilon^{2i}$ for some $i\in\mathbf Z$. It follows that $\alpha\varepsilon^{-i}$ is fixed or negated by conjugation. This element lies in $\mathbf Z[\sqrt m]$ and is primitive there, since multiplication by the unit is an integral change of basis of determinant $\pm1$. In the first case $A=1$ and in the second $A=m$, both impossible.

For (2) put $t=\sqrt m/d$, $\gamma=\alpha/d$. Then $\gamma\in\mathbf Z[t]$ and $\varepsilon=U+gd t$ is a unit of this order. The same nonreturn holds for $\gamma$, as a rational translate of a power would give one for $\alpha$ upon multiplication by $d^k$. This avoids any extra primitivity or unit assumption on the new coordinates. We have $t>1$ since $t^2$ is a nonsquare integer.

## 2. Two adjacent fractions

Write $M=\log t$, $L=\log|\gamma\bar\gamma|$ and $z=(\log|\gamma|-\log|\bar\gamma|)/2$. The two absolute values of $\gamma^k\varepsilon^{-j}$ are $\exp(kL/2\pm(kz-jR))$. Their maximum is at least $t$, since the two embeddings differ by $2t$ times a nonzero integer. Hence
$$
                        2M\le kL+2|kz-jR|.                          \tag{4}
$$
We have $R>M>0$. First choose $n$ so that $nM\le R\le(n+1)M$. There are adjacent fractions $a/q,b/r$ bracketing $z/R$ in either order with
$$
             1\le q\le n<r\le2n,\qquad |ar-bq|=1.
$$
Start with consecutive integers bracketing $z/R$ and repeatedly insert the mediant, retaining a bracketing subinterval. Stop just after inserting the first denominator greater than $n$. The sum of denominators increases strictly, and the determinant stays $\pm1$.

Multiply (4) at $(q,a)$ by $r$ and at $(r,b)$ by $q$. The two weighted absolute errors sum to $R$. Therefore
$$
 \frac L R\ge \frac{(q+r)M/R-1}{qr}
 =\left(\frac M R\right)^2+
   \left(\frac1q-\frac M R\right)\left(\frac M R-\frac1r\right).
$$
Both factors in the product are nonnegative. They can only decrease when $q,r$ are replaced by $n,n+1$. This gives $n(n+1)L\ge(2n+1)M-R$. For **any other positive integer** $h$, the product $(1/h-M/R)(M/R-1/(h+1))$ is nonpositive, so the same linear inequality holds at $h$ as well. Exponentiating gives (2), and setting $d=1$ gives (1) and (3).

If the actual second coefficients of the two translates are $w_{q,a}$ and $w_{r,b}$, replace $M$ in each use of (4) by $M+\log|w_{k,j}|$. This adds $\log|w_{q,a}|/q+\log|w_{r,b}|/r$ to the lower bound on $L$ for this pair of fractions.

## 3. Repeated factors at a proper convergent

On the benchmark let $x=29^b$, $b=227+256j$, $U=13x$, $U^2+1=mp^2$ with $p$ prime and $p^4\ge x^3$, and write $m=Df^2$ with $D$ squarefree. Then $m\ge10$ since $2,5\mid m$, $\varepsilon<27x$ and $m^2\le170^2x$. For every convergent $u/w$ of $\sqrt m$ preceding the fundamental solution $U/p$, its complete denominator is $A=|u^2-mw^2|$ with $1<A\le2\sqrt m<m$. Indeed $A$ is the usual complete-quotient denominator $Q$, and $Q\le\sqrt m+P<2\sqrt m$ for the complete quotient $(P+\sqrt m)/Q>1$. The first unit is the terminal convergent. See [Note 51](51-short-negative-pell-periods.md).

Choose $d=\gcd(u,f)$ in (2). At index seven this gives
$$
     d^{194}m^{15}\le \varepsilon^2 A^{112},\qquad
     d^{388}\le 2^{224}\,27^4\,170^{82}\,x^{45}.                   \tag{5}
$$
This bounds the part of the numerator shared with the **moving** square factor of $m$, with exponent $45/388$ in $x$. The immediate comparison $d^2\le A$ gives exponent $1/8$. Inequality (5) does not bound the factors of $f$ that miss the numerator.

At the boundary $\log p/\log U\to3/4$, (3) gives $A\ge U^{1/16-o(1)}$ for **every** proper convergent. The next partial quotient is then at most $U^{3/16+o(1)}$. If $m$ is subpower in $U$, the exact bounds still hold but need not imply a positive power of $U$. Nothing in (1)–(5) forces an input violating a lower bound.

## 4. Every primitive Gaussian direction below the first return

Use the notation $U+i=\alpha_0\pi^2$ of [Note 53](53-gaussian-orientations-and-pell-norms.md), with $\mathcal N\pi=p$. Put
$$
         T=\max_{n\ge1}\left(\frac{m^{2n+1}}{\varepsilon^2}\right)^{1/(2n(n+1))}.
$$
By §2 the maximum is attained at $\lfloor 1/s\rfloor$ and $T\le\sqrt m$. For any nonzero Gaussian integer $v$ with $\mathcal Nv<p$,
$$
        |\operatorname{Im}(\alpha_0 v^2)|\ge T,\qquad
        2|\operatorname{Re}(\alpha_0 v^2)|\ge T.                     \tag{6}
$$
First take $v$ primitive in its two integer coordinates. The unimodular basis in Note 53 shows the imaginary part is a primitive norm. It is nonzero and has absolute value greater than one by the first-return statement of that note. Apply (1) if it is below $m$, with the bound immediate otherwise. For the real part use $(1+i)v$ when $\mathcal Nv$ is odd. This is primitive, its imaginary expression is twice the old real part, and this nonzero even value cannot have absolute value one. When $\mathcal Nv$ is even the two coordinates of $v$ are odd. Use $(1+i)v/2$, which is primitive and has norm below $p$. Its imaginary expression is half the old real part. Finally removing a common factor of the original coordinates only decreases both absolute values. This proves (6).

## 5. Hypotheses and checks

* [FareyPrincipalGap.lean](../lean/FareyPrincipalGap.lean) constructs the fractions and proves the interpolation with its nonnegative remainder.
* [QuadraticReturnPair.lean](../lean/QuadraticReturnPair.lean) handles integrality, primitive coordinates and nonreturn, assuming that the norm-one units of the maximal order are the signed even powers. [QuadraticNormGap.lean](../lean/QuadraticNormGap.lean) proves the embedding estimate and (1) at every index. [QuadraticNormOverlap.lean](../lean/QuadraticNormOverlap.lean) uses scaling to prove the index-seven inequality for (2) and the transfer giving (5). The family-specific unit input, continued-fraction interpretation and (6) use the written arguments above.
* [Integer replay](../scripts/quadratic_norm_gap.py) checks 37,944 power inequalities on 4,216 primitive norms, including 111 with nontrivial overlap. It checks all 46 proper convergents in the sample. All comparisons with $\varepsilon^2$ use integer squaring with sign checks.

The maximal-order condition matters in (2). For $U=7$, $m=50$, $g=1$, the maximal-order generator is $1+\sqrt2$ and $\varepsilon=(1+\sqrt2)^3$. Here $(5+\sqrt{50})^3=125\varepsilon$ and $d=5$ gives normalized norm one. The index-seven inequality fails since $2^{15}>\varepsilon^2$.
