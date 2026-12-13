# 00M. Packing cross-polytopes and constructing large abc ratios

[Nine-page paper](../papers/packing-and-extreme-abc-triples.pdf) · [LaTeX](../papers/packing-and-extreme-abc-triples.tex) · [Rational certificate](checks/check_polynomial_packing.py) · [Output](checks/packing-results.txt)

## What the proof gives

Write $\Delta_n$ for the supremal upper density for translates of a common $\ell_1^n$ ball and $D=\limsup\Delta_n^{1/n}$. Our argument gives

$$
D\le 2\exp(-1-0.05799)<0.694306 .
$$

It gives infinitely many primitive $a+b=c$ with $P=\operatorname{rad}(abc)$ satisfying

$$
\log(c/P)>6.7889\,\frac{\sqrt{\log c}}{\log\log c}.
$$

The comparison here is with [Curtis Bright, Theorem 3.1](https://arxiv.org/pdf/2301.11056#page=8), which gives 6.563. These are **lower bounds** on how large $c/P$ can be. They are compatible with the upper bound in abc. We use Bright's lattice construction, with the estimates repeated in Section 7 so the limiting constants can be checked. The derivation is independent of the recent abc proof.

For $K(s)=\sup c/P^s$ and $s_m=\sup\log(c/m)/\log P$ over positive primitive triples, Section 8 gives

$$
\begin{aligned}
\liminf_{u\downarrow0}u(\log(1/u))^2\log K(1+u)&\ge e^{1.05799},\\
\liminf_{m\to\infty}(\log m)(\log\log m)^2(s_m-1)&\ge e^{1.05799}.
\end{aligned}
$$

The scale can be selected for each $u$ or $m$. No assumption about the spacing of record triples is needed.

## Where the gain comes from

1. **The logistic distribution.** Its entropy and mean absolute difference give a first packing bound $D\le 2/e$. Restrict attention to words with prescribed empirical averages. Averaging the number of centers in translates converts a bound on local code size into a bound on packing density.
2. **Weighted spherical codes.** Embed the distance $|x-y|$ as a squared Hilbert distance using indicators of half-lines. Use sixteen orthogonal directions, keeping the remaining positive semidefinite kernel in the estimate. Section 3 gives the degree calculation underlying the [Kabatiansky–Levenshtein bound](https://arxiv.org/pdf/1212.5966#page=5).
3. **A common variable.** At each position, the sixteen entries are polynomials of a single scalar. Split into parity classes before clearing the normalizations. The same monomial may come from different spherical blocks. Counting it once bounds the rank by a weighted generating series. Section 4 uses the trace inequality to convert the rank bound into a bound on the number of words. One can take the smaller of the joint and separate exponents. For the sixteen functions in the certificate the joint exponent is below $0.1097157445$ and the separate exponent is above $0.1101781570$. Other parameters can favor the separate count.
4. **An explicit certificate.** The input density and change of variable are specified by eight rational coefficients. The remaining sixteen numbers fix the degrees. The certificate checks orthogonality, weight inequalities, series errors and the final logarithmic comparisons with exact rational arithmetic.

## Reproduction and limits

From the repository root with Python 3.11 or newer run

```sh
python3 -B proofs/checks/check_polynomial_packing.py
```

Use the ordinary interpreter with assertions enabled. No third-party libraries are needed. The printed inequalities round outwards. For the proof of the numerical enclosures see Section 6.

The certificate verifies the finite arithmetic. The asymptotic packing and number-theoretic arguments are written proofs for review. The packing theorem assumes translates with the same orientation. The comparison with earlier work is limited to the cited estimates. Priority remains to be established.
