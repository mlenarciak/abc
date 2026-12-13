# Smaller explicit bounds for effective abc

[Paper 00A](../papers/refining-effective-abc.pdf) · [TeX](../papers/refining-effective-abc.tex) · [Stop-loss proof](../papers/geometric-stop-losses.pdf) · [Digit estimates](../papers/smaller-digits.pdf) · [Lean endpoints](../upstream/refinements/ABCRefined.lean) · [Reproduction](../upstream/refinements/README.md)

[OpenAI's proof](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1) supplies the construction we refine. The [direct transfer](00-effective-abc.md) uses their published inequality. The bounds here change several steps inside that construction. They use no assumption from Corollary 3.12.

## The main estimates

Let $a+b=c$ have positive coprime summands, $H=\log c$, $R=\log\operatorname{rad}(abc)$ and $L=\log\log\log H$. For $H>e$ and $L\ge1380$ we obtain

$$
 (H-R)(L+130)<192.93H,\qquad
 (H-R)(L+1.9)<123.428H\ \ \text{if } a=1,\ \log\operatorname{rad}(b)\le100.
$$

Here $L$ is the **fourth** iterated logarithm of $c$. The starting point is enormous. [Formal inequalities](../upstream/refinements/RefinedDefect.lean)

To compare numerical thresholds fix $T(m)=2^{k_m^3}$ where $k_m=2^{(2^m)^{50}}$. Write $x=29^j$ and $F_j=169x^2+1$. The table holds for **every** $h^2\mid F_j$ and **every** representation $F_j=DY^2$ in positive integers, including those with nonsquarefree $D$.

| Starting point | Square divisor | Cofactor |
|---|---|---|
| $6j\ge T(40)$ | $h^{11}<377^{11}F_j$ | $F_j^9<377^{22}D^{11}$ |
| $6j\ge T(57)$ | $h^{16}<377^{16}F_j$ | $F_j^{14}<377^{32}D^{16}$ |

Consequently $h^4\ge x^3$ forces $6j<T(40)$. In the first range we also have $D^2>170^2x$. No step holds any prime divisor of $h$ or $D$ fixed. The proof uses $h\operatorname{rad}(F_j)\le F_j$, the preceding radical estimates before inversion and $\operatorname{rad}(169x^2)\le377$. [Height estimates](../upstream/refinements/RefinedABC.lean) · [Integral form](../upstream/refinements/RefinedKernel.lean)

## What changes in the proof

1. **Rounding alone.** With OpenAI's original parameters and internal loss $\eta/100$, the least feasible log-height is $\exp(1000k^{10000})$ at $s=\lceil e^{4000/\eta}\rceil$, $k=2^{\lceil s^{300}/\log2\rceil}$. At $\eta=64000/170667$ this lies strictly above $T(92332)$ and at most $T(92333)$. The direct theorem uses $T(170667)$. [Parameter equivalence](../upstream/refinements/OptimalCaseHeight.lean) · [Tower comparison](../upstream/refinements/OptimalTower.lean)
2. **Counting in one direction.** On a finite box with slot weights $w_i$ and geometric masses proportional to $\exp(-i w_i n_i/Z)$ for $1\le i<s$, write $V=\sum_i w_i n_i$. For all real $B$ we prove $\mathbb E[(V-B)_+]\le(s-1)Z\exp(-B/Z)$. Summing this bound at the thresholds actually used in the coefficient tests avoids a common quadratic majorant. The continuous quadratic model has sharp leading loss between $3.94001753$ and $3.94001754$. The finite estimate gives $3.27$. [Exact recursion](../upstream/refinements/GeometricBox.lean) · [Test count](../upstream/refinements/GeometricBudget.lean) · [Scope of the quadratic bound](../upstream/refinements/QuadraticEnvelope.lean)
3. **Restoring the degree.** We keep the sign of the initial order loss through specialization. We increase one global degree allowance without changing the multiplicities of the prime factors. The two budgets give
   $$
   R>(1-3.182\epsilon-42/s)H-0.088\epsilon\log a+1.09\epsilon U,
   \qquad U=\sum_{n\in(a,b,c)}(2\log\operatorname{rad} n-\log n)_+ ,
   $$
   for $a\le b$, $0<\epsilon\le1/8$, $\epsilon(\log s+2.568)\ge1$ at the revised scales. For a summand equal to 1, use $U\ge2R-H-2\log\operatorname{rad}(b)$. For two $d$-th powers use $U\ge2R-(1+4/d)H$. [Signed estimate](../upstream/refinements/WideSigned.lean) · [Power bound](../upstream/refinements/PowerMass.lean)
4. **Digit count.** The revised construction at $s\ge10^{10}$ takes $k$ to be the least power of two with $\log k\ge110000000(s^{59}+s^{58})$. It needs $H\ge\exp(1000 k^7)$. At the shortest length this cost lies strictly above $T(39)$ and at most $T(40)$. These comparisons are specific to these parameter choices. [Digit record](../upstream/refinements/DigitParameters.lean) · [Schedule](../upstream/refinements/DigitSchedule.lean) · [Comparisons](../upstream/refinements/NumericalTowers.lean)

## The quartic endpoint

For odd coprime $r>z>0$ with $3\nmid rz$ write $r^4+z^4=Dy^2$ with $D$ squarefree and $J=\operatorname{rad}(rz(r-z)(r+z))$. Set $W=J\sqrt D$. The [two-power estimate](../upstream/refinements/QuarticMass.lean) applied to $z^8+(r^8-z^8)=r^8$ gives, for positive integers $p,q$,

$$
 W\le r^{4-p/q}\quad\Longrightarrow\quad
 r^8<3^{T(m)},\qquad
 m=\max\left(40,\left\lceil \frac{12862000q}{346573p}\right\rceil\right).
$$

For $p/q=1/16$ this gives $m=594$ in place of $8192000$. The [finite searches](../upstream/refinements/RefinedSearch.lean) have proved membership equivalences for the strict quartic test and the benchmark prime search. They do not determine the existence of qualifying squares on the individual rows [483](70-the-exact-squarefree-kernel-at-483.md) and [739](69-reciprocity-on-the-trace-words.md).

## Exact computation through 32768

The [sieve](../upstream/refinements/checks/quartic_sieve.cpp) checks $(J^2D)^8<r^{63}$ using integers. It finds **830 strict exceptions among 54,397,479 admissible pairs**. Of these, 348 have $y>1$ and 101 have $z=1$. The unique maximum of $r^{63/16}/W$ is between $765.904$ and $765.905$, attained at

$$
 (r,z,J,D,y)=(15859,17,1007776014,2004907538,5617).
$$

The only pair satisfying the stronger test $W<r^{16/5}$ is $(1331,113)$. All these counts concern $r\le32768$ only. The [comparison script](../upstream/refinements/checks/quartic_box.py) checks the number of inputs by Möbius inversion and the maximum by exact rational comparison. A [separate GP program](../upstream/refinements/checks/quartic_box.gp) uses squarefree decomposition directly. The numerical search is separate from the Lean proofs of the global bounds.
