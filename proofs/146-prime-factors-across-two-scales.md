# Prime factors across two scales

[Paper 50](../papers/prime-factors-across-two-scales.pdf) · [TeX](../papers/prime-factors-across-two-scales.tex) · [TwoScalePolygon](../lean/TwoScalePolygon.lean) · [two_scales_gini.py](../scripts/two_scales_gini.py)

## The squareclass estimate

Write $N=\log M$, $J=\log D$ for integers $M,D\ge2$. Measure the share of each prime in these logarithms by
$$
 f_\ell=\frac{v_\ell(M)\log\ell}{N},\qquad
 g_\ell=\frac{v_\ell(D)\log\ell}{J},\qquad
 \Xi=\sum_{\ell,k}\min(f_\ell g_k,g_\ell f_k).
$$
For $a\in\mathbf Q^\times$, $b\in\mathbf Z\setminus\{0\}$ assume that $(1+a/M)/(1+b/D)$ is a nonzero rational square. Then
$$
 \frac{\log|b|}J\ \ge\ \frac{\Xi}2-
 C\left(J^{-1/3}+\frac{J+h(a)}N\right)
$$
with $C$ absolute and $h(u/v)=\log\max(|u|,|v|)$ in lowest terms. Section 8 gives the version for fixed higher powers. In the case $M=q^n,D=q^j$, with $q\ge2$ fixed, $h(a)=o(n)$, $j\to\infty$, $j=o(n)$, this forces $|b|\ge q^{(1/2-o(1))j}$.

The proof chooses a polygon by sorting the slopes $f_\ell/g_\ell$. Its area is $1-\Xi/2$, and its support function bounds the common denominator of all the monomials in an auxiliary polynomial. A system of linear equations creates a gap in a Taylor series. At the rational point, the gap forces many derivatives to vanish. A Wronskian in the second variable bounds the possible multiplicity at a rational point of large denominator.

## Applications

- Two approximations $A/B,A'/B'$ to the same $\sqrt m$ at separated logarithmic scales, with nonzero norms of subpower size at their respective scales, have vanishing overlap of prime-power distributions for every choice $D\in\{A^2,mB^2\}$, $M\in\{(A')^2,m(B')^2\}$. Section 6 also gives a simultaneous assignment of disjoint prime sets to numerators and denominators of selected convergents.
- For positive integers $m,p$ with $mp^2=1+169\cdot 29^{2n}$, $n\ge1$, put $H=\log(2+A+B\sqrt m)$ for any positive integers $A,B$. Corollary 4 gives
$$
 \log |mB^2-A^2|\ \ge\ v_{29}(AB)\log 29
     -O(H^{2/3}+H^2/n).
$$
- If $w_{29}(p)$ is the smallest number of terms $\pm29^e$, $e\ge0$, summing to $p$, then Corollary 5 gives
$$
 w_{29}(p)\gg\sqrt{\frac n{\sqrt n+\log m}}.
$$
There is no primality assumption on $p$. The bound grows when $\log m=o(n)$. It leaves open whether that regime occurs infinitely often.

Lean checks the support identities, overlap inequality and leading dimension calculation. The Python script checks finite profiles, lattice counts, divided derivatives and Pell squareclasses. The approximation theorem and its applications are written proofs.
