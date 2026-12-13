# Airy functions and exceptional abc triples

[Paper](../../papers/airy-endpoint.pdf) · [TeX](../../papers/airy-endpoint.tex)

Max Lenarciak · dltviaggi.it · 13 December 2026 · AI-assisted research draft

The paper proves a finite packing estimate, a bound on ordered differences and a lower bound on the number of distinct heights among exceptional triples. We use H = log c and E = log(c/rad(abc)). These are conventional mathematical proofs. The scripts verify particular calculations and run finite tests. There is no Lean verification of this paper.

## Dependencies

Theorems 1, 3, 4 and 5 use the interval definition of A in Section 1. The proof gives e ≤ A ≤ 4 directly. The first example in Section 3 uses A₀ = e. The last two examples use log A₀ = 1.07849108 from Sections 6 and 7 of [Spectral projections for packing cross-polytopes](../../papers/spectral-packing.pdf). Section 6 identifies A = exp(1 + Γ\_*) and Section 7 proves Γ\_* > 0.07849108.

The [companion checker](../spectral-packing/README.md) is `verify_fourier.py` with `coefficients.txt` (SHA-256 `71033291803902f7b86f7c467e6b9c10aed40622f700bce021b210d83d2d6e22`). Its instructions cover the separate 64-dimensional calculation. Our script takes its lower bound as input. The finite examples give no increase in the asymptotic coefficient 4√A.

## Reproduce the checks

Use Python 3.10 or later. Run the commands from this directory. The numbers in `finite.log` sometimes exceed the conservative bounds in the paper.

```sh
sha256sum -c SHA256SUMS
python3 -B finite.py
python3 -B series.py
python3 -B ordered.py
```

- `finite.py` evaluates the Airy trial and verifies the table in Section 3 using integer and rational arithmetic, the prime sieve and explicit logarithm bounds. In the largest row it checks that log c ≤ 10¹³ and E ≥ 730000 are compatible with more than exp(4000) distinct values of c by Theorem 4.
- `series.py` checks coefficients in the prime mean, the choice of dimension and the two final normalizations using truncated series over the rationals. The paper justifies the error terms.
- `ordered.py` tests finite Fourier expansions, the entropy comparison and the binary rank construction. It also checks the passage from an integer cluster to reduced pairs by exact arithmetic.

Optional diagnostics require NumPy. They check 72 seeded matrix systems with floating-point quadrature and eigensolvers. Neither these diagnostics nor the finite samples in `ordered.py` are used to deduce the theorems.

```sh
python3 -B matrices.py
```

## Rebuild the paper

In a writable copy with pdfLaTeX, New TX fonts, fancyhdr, mathtools and microtype, run the following from this directory. The fixed timestamp makes local reproduction easier. Binary hashes can vary across TeX installations.

```sh
cd ../../papers
export SOURCE_DATE_EPOCH=1797192000 FORCE_SOURCE_DATE=1
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error airy-endpoint.tex
done
```

*stay kind, stay humble, stay curious. its a brave new world.*
