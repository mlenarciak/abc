# The smallest conductor in an integral simplest-quartic family

Let $U>0$ be odd, $N=U^2+1=D a^2$ with $D$ squarefree, and $\varepsilon=U+\sqrt N$. Put $K=\mathbf Q(\sqrt D)$ and use the notation
$$
 \varepsilon^n=U_n+S_n\sqrt N,\qquad
 W(b)=\prod_{\substack{q\nmid D\\v_q(b)\ {\rm odd}}}q,\qquad
 C_n=\prod_{\substack{q\nmid N\\v_q(S_n)\ {\rm odd}}}q .
$$
For each positive odd $n$ let $F_n$ be the conductor over $\mathbf Q$ of the splitting field of
$$
                  X^4-4U_nX^3-6X^2+4U_nX+1.
$$

**Theorem.** For odd $n>1$ there is a gap
$$
 \frac{F_n}{F_1}\ge5
$$
except for $U=1,n=7$, when $F_n=F_1$. Equality at five occurs precisely when $n=3$ and $4U^2+1=5z^2$ for some integer $z$. In particular $U=19$ gives $F_1=2896$, $F_3=14480$. If $n$ and $N$ share a prime, then $F_n/F_1>8$.

If $\varepsilon$ is fundamental, [Note 83](83-integral-simplest-quartics.md) shows that the parameters $\pm4U_n$ exhaust the integer simplest-quartic parameters with quadratic subfield $K$ and cyclic quartic splitting field. Consequently $F_1$ is the **minimum conductor** over that entire family. For $U=13\cdot29^b$ it occurs precisely at $\pm4U$ by [Note 12](12-supported-pell-units.md) and the strict gap. The comparison along the sequence itself needs no fundamentality hypothesis.

## 1. The local discriminants

Suppose $b>0$ is odd and $\eta$ is a norm-minus-one unit of $K$ positive at the chosen real embedding. Consider
$$
       L=K(\sqrt B),\qquad B=2b\sqrt D\,\eta .
$$
This is cyclic quartic by the order-four lift of [Note 83](83-integral-simplest-quartics.md), since the norm of $B$ is $4b^2D$. Here $D\equiv2\bmod8$, so $\Delta_K=4D$.

At the unique prime $\mathfrak p$ over 2 we have $v_{\mathfrak p}(\sqrt D)=1$, $v_{\mathfrak p}(2)=2$ and $v_{\mathfrak p}(B)=3$. Divide by the square $D$ to obtain $B'=B/D$ of valuation one. The polynomial $X^2-B'$ is Eisenstein at $\mathfrak p$. The local integral basis is $1,\sqrt{B'}$. Indeed, in the extension the valuations of $x$ and $y\sqrt{B'}$ for nonzero $x,y\in K_{\mathfrak p}$ have opposite parity, so their sum is integral exactly when both coefficients are integral. The basis discriminant is $4B'$, giving relative exponent five.

At an odd prime of $K$, removing an even power of a local uniformizer leaves valuation zero or one. In the first case the basis discriminant is a unit. In the second the same integral basis argument gives exponent one. Over an odd $q\mid D$ the valuation of $B$ is $1+2v_q(b)$ and the residue degree is one. Over $q\nmid2D$ the valuations are $v_q(b)$, and the residue degrees sum to two. Thus
$$
 \operatorname N_{K/\mathbf Q}(\mathfrak d_{L/K})=2^5(D/2)W(b)^2,\qquad
 \Delta_L=(4D)^2\,2^5(D/2)W(b)^2=(4D)(8D W(b))^2.
$$
The three nontrivial characters are the quadratic character of $K$ and two inverse faithful characters. By the [conductor–discriminant formula, Conrad, Theorem 5.8](https://kconrad.math.uconn.edu/blurbs/gradnumthy/cfthistory.pdf#page=13), $\Delta_L=\Delta_K F(L)^2$. Therefore
$$
                  F(L)=8D W(b),\qquad F_n=8D W(aS_n).             \tag{1}
$$
In the second formula use the radicand $2aS_n\sqrt D\,\varepsilon^n$ from Note 83.

## 2. An exact identity at the old primes

Let $q\mid N$ be odd. Then $v_q(S_n)=v_q(n)$ for every odd $n$. If $q\nmid n$ this follows from $S_n\equiv nU^{n-1}\bmod q$. Otherwise $S_n/S_{n/q}=S_q(U_{n/q})$ and $q\mid U_{n/q}^2+1$, so [Note 84](84-pell-prime-power-layers.md) gives
$$
                 S_q(U_{n/q})\equiv q\pmod{q^2}.
$$
Induction on $n$ proves the formula. Thus the primes outside $N$ enter exactly through $C_n$. Among the primes of $a$ outside $D$, odd multiplicity in $n$ switches membership in $W$. This gives
$$
 \boxed{\quad\frac{F_n}{F_1}
    =C_n\prod_{\substack{q\mid a,\ q\nmid D\\ v_q(n)\ {\rm odd}}}
            q^{(-1)^{v_q(a)}}
    \ \ge\ \frac{C_n}{\operatorname{rad}(\gcd(a,n))}.\quad}        \tag{2}
$$

Outside the two exceptions in [Note 85](85-all-odd-pell-indices.md), $C_n\ge L(n)\ge n^2$. If $(n,N)=1$ this gives $F_n/F_1\ge n^2$. The two exceptional values are exactly the ones in the theorem, by (2). If $(n,N)>1$ then $F_n/F_1\ge n$. Here an odd prime of $N$ is $1\bmod4$, so the only case with $n<9$ is $n=5$. The step at five has $C_5\ge25$. If it is prime then it is one modulo 5 by Note 84 and one modulo 4 by the norm identity. Thus $C_5\ge41$. If it has at least two primes then each is at least nine by the rank bound. In either case $F_5/F_1\ge41/5>8$.

## 3. After removing a square prime

Write $N=m p^2$ with $p$ an odd prime, $p\nmid m$, $m=Df^2$. Thus $a=pf$. Let $F_*$ denote the conductor of the smaller field $L_m=K(\sqrt{2f\sqrt D\,\varepsilon})$. Formula (1) gives $F_*=8D W(f)$ and $F_1=pF_*$. At the pure index $p^k$ the identity takes the form
$$
 \frac{F_{p^k}}{F_*}
       = p^{[k\ {\rm even}]} C_{p^k}
       \ \ge\ p^{k(k+1)+[k\ {\rm even}]} .                       \tag{3}
$$
The bound in (3) uses only Note 84. In particular $F_p/F_*=C_p\ge p^2$. At $U=43$, $m=74$, $p=5$ the exact values are $F_*=592$, $F_1=2960$, $F_5=6479203792$ and $C_5=461\cdot23741$.

On a size-qualified benchmark hit put $x=29^b$ and $U=13x$. The assumption $p^4\ge x^3$ implies $m\le170\sqrt{x}<p$ on the benchmark progression. Consequently
$$
        F_{\min}(K)=p F_*\ \ge\ 8 D p
               \ \ge\ \frac{8}{170^{3/2}}D^{5/2}.
$$
A uniform existence theorem for an integral simplest quartic over each such quadratic subfield with conductor $\ll D^{5/2-\delta}$ for some fixed $\delta>0$ would imply benchmark finiteness. Indeed the comparison would bound $D$, then $p$ and finally $x$. **This is a sufficient condition only.** Equations (1)–(3) explain why shifting to a higher Pell index cannot furnish that upper bound.

## Verification

[PellConductorWeight.lean](../lean/PellConductorWeight.lean) proves the old-prime multiplicity, the gain and loss products in (2), and the parity factor in (3) for the arithmetic weight $W$. The local field calculation and the minimum over integral parameters are written arguments.

[The PARI/GP script](../scripts/pell_conductor.gp) compares absolute and relative discriminants at 160 pairs, including 80 direct conductor computations. It also checks the exceptional indices, the examples above, and four cofactor fields by direct conductor computation.
