# Certificates for spectral packing

[Paper](../../papers/spectral-packing.pdf) · [TeX](../../papers/spectral-packing.tex)

Max Lenarciak · dltviaggi.it · 13 December 2026 · AI-assisted research draft

The two certificates control opposite directions of the matrix entropy problem. The lower trial in Section 7 proves the packing and abc estimates. The upper calculation in Section 10 limits that method.

| Input | Consequence |
| --- | --- |
| 64 rows, 36 trigonometric degrees, 6,144 quadrature nodes | Γ_* > 0.07849108, limsup Δₙ^(1/n) < 0.6802167, admissible arithmetic coefficient 6.85885 |
| 96 scalar modes, 704 intervals, 85,505,360 frequency cells | Γ_* < 0.0787072, 2 exp(−1−Γ_*) > 0.680069, 4 exp((1+Γ_*)/2) < 6.8596 |

The second row only bounds the stated formulas. It does not imply a lower bound for packing density or an upper bound on the size of exceptional abc triples. These are conventional proofs with exact arithmetic verifiers. No Lean certificate is claimed.

## Verify the two inequalities

Use a writable copy with Python 3.9 or later, NumPy, and GNU C++20 with signed 128-bit integer support and undefined-behavior checks. Use the supplied options and leave assertions enabled. Check the manifest before running the verifiers.

```sh
sha256sum -c SHA256SUMS
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B verify_fourier.py
sh run.sh
python3 -B audit.py
```

- `verify_fourier.py` reads `coefficients.txt`, which lists the upper triangles of the 36 real symmetric coefficient matrices. It checks quadrature, logarithms, matrix tangent estimates, the gain and its numerical consequences in arbitrary-precision integer or rational arithmetic. A floating-point eigensolver only proposes integer frames, which undergo exact tests at every node. The last digits may vary. See `verify.log` for one run. Allow about ten minutes on a single core.
- `run.sh` uses `make.py` to produce the rational interpolation table `coeff.inc`, compiles `check.cpp` with integer overflow checks, and runs the resulting `check` on `weights.txt`. The table gives 96 signed coefficients on each of 704 intervals. The checker uses outward interval arithmetic and must report PASS. Floating-point displays play no role in the bound. See `audit.log` for the expected output.
- After `run.sh`, the supplementary `audit.py` checks the coefficients, reproduces monomials through both interpolation degrees, and verifies the rational comparisons. The expected output is in `audit-algebra.log`.

Optional numerical diagnostics use NumPy. Their reference logs are `test-circle.log` and `dual.log`.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B test_fourier.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B test_dual.py
```

## Choosing the inputs

For the lower trial we used p = cot(θ/2). Real entries for rows and columns of the same parity use 1−cos(kθ), and opposite parities use sin(kθ). The energy is diagonal in the coefficients and the mass quadratic form on either parity is 2π min(j,k). We preconditioned by a Cholesky factor of their sum, evaluated the entropy on a midpoint angular grid and used analytic derivatives of traces in a limited-memory BFGS search. We enlarged the matrices in stages, diagonalized the mean in each parity block by a constant orthogonal basis change and rounded coefficients scaled by 10^14.

For the upper estimate we used odd powers of tan(πz/4), starting at the third power to keep the boundary derivative fixed. We initialized the coefficients with overlapping Gaussians and optimized piecewise constant values with a smoothed maximum over sampled frequencies, a midpoint rule in the angle and analytic gradients through Fourier sums. We successively enlarged the table, reduced the smoothing and rounded the values scaled by 2^27.

Neither check depends on convergence or optimality of the searches.

## Rebuild the paper

The single TeX file uses pdfLaTeX with New TX fonts, fancyhdr, mathtools and microtype. We fixed the build timestamp. PDF hashes can vary across TeX installations.

```sh
cd ../../papers
export SOURCE_DATE_EPOCH=1797192000 FORCE_SOURCE_DATE=1
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error spectral-packing.tex
done
```

*stay kind, stay humble, stay curious. its a brave new world.*
