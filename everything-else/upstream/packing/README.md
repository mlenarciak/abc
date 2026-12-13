# Cross-polytope packing and extreme abc ratios

[Lean statements](BrightQuarticABC.lean) · [Packing theorem](BrightQuarticPacking.lean) · [Audit](AuditQuartic.lean) · [Verification](VERIFICATION.txt)

The Lean theorems use namespace `BrightABC.Quantile.Quartic`. Let

    E = exp(1.057994084) > 2.880586974
    D = 2/E < 0.694302939.

## Results

* `uniform_covered` bounds covered Lebesgue volume for all translative
  packings by balls of the ℓ₁ norm. In all sufficiently large dimensions
  n, for every fixed radius, every sufficiently large cube has covered
  fraction at most 0.694302939ⁿ. The threshold on side length is uniform
  over centers of the cube and over packings. The theorem `covered`
  gives the corresponding bound with any base strictly larger than D.
* `sharp` gives the lattice density estimate with base D. The proof
  integrates over a fundamental parallelepiped.
* `extreme` gives positive coprime integers a+b=c with log c exceeding
  any given bound and

      c > rad(abc) exp(A √(log c) / log(log c)).

  Every A in (0,4√E) is admissible. `extreme_678891681` gives A=6.78891681
  and `extreme_67889` gives A=6.7889 directly.
* `forward` and `inverse` prove liminf lower bounds of E for

      u (log(1/u))² log K(1+u)       as u decreases to zero
      log m (log(log m))² (s(m)−1)   as m tends to infinity.

  Here K and s can be any real-valued majorants of the corresponding
  ratios over positive primitive triples. The hypotheses are printed
  in `AuditQuartic.lean`. No abc upper estimate enters the construction.

## Proof map

The quartic parameters give a separate rational certificate from the
degree-eight calculation of [Paper 00M](../../papers/packing-and-extreme-abc-triples.pdf).
The [later coefficient 6.85885](../../proofs/00z-large-abc-ratios.md) has a written proof. Here we verify 6.78891681 in Lean. The formal real coordinate is twice the paper's Q, so the differential
entropy increases by log 2, the expected energies double, and the final
exponential rate is unchanged.

* `BrightHarmonic*`, `BrightKL` and `BrightCompression` derive the
  spherical positive semidefinite inequalities and the simultaneous
  rank bound on several polynomials of one scalar.
* `BrightFlow*` constructs a continuous quantile coordinate by inversion,
  controls the information and energy moments, and computes the projections.
  `BrightFiniteData` connects polynomial integrals to those statements.
* `BrightCoefficients`, `BrightPolynomial`, `BrightLogBounds` and
  `BrightMonomial` justify exact integer and logarithmic calculations.
  `BrightData16`, `BrightQuartic`, `BrightWeights16` and `BrightRate16`
  verify the explicit sixteen-coordinate certificate. All computational
  proofs are accepted by the Lean kernel. `generate.py` reproduces the
  data with Python rational arithmetic. The optional comparison against
  separate spherical rates in the generator is
  checked in Python and is unnecessary for the Lean conclusions.
* `BrightTranslates`, `BrightCovered` and `BrightQuarticPacking` give
  the expanding-cube bound including partial balls at the boundary.
* `BrightLattice`, `BrightTransfer`, `BrightKernel` and the arithmetic
  sources they import turn density and the prime number theorem into a
  family of positive primitive triples. `BrightBudget` derives the uniform
  limits and the large ratios. `BrightQuarticABC` combines these results.

## Quartic certificate

In the notation of Section 5 of Paper 00M, write $L_2(z)=(3z^2-1)/2$ and $L_4(z)=(35z^4-30z^2+3)/8$. Use the following density and weight in place of its degree-eight choice.

$$
\begin{aligned}
2f(z)&=1+10^{-6}(181565L_2(z)+21135L_4(z)),\\
W(z)&=1+10^{-6}(97650L_2(z)+9980L_4(z)).
\end{aligned}
$$

With $t=(1+z)/2$ and $u=(1-2t)^2$, these are the two rational polynomials $D(t),W(t)$ in [BrightQuartic](BrightQuartic.lean). The sixteen tests in [BrightData16](BrightData16.lean) use orthogonalization for the derivative inner product with weight $t(1-t)W(t)$. The generator uses fractions for the projections, truncations and logarithmic bounds. In [BrightRate16](BrightRate16.lean) the cost is at most 0.895036358 and the simultaneous rate is at most 0.109709215. Together with the entropy estimate these give a gain of at least 0.057994084.

## Reproduction

Follow the [Linux setup](../README.md#reproduction-on-linux) through the Mathlib cache step. From `upstream/` run

```sh
python3 -B -u verify.py --packing --openai "$work/math" --mathlib "$work/mathlib4" --workers 2 --fresh
```

The [manifest](sources.json) covers all 66 modules including the audit. The verifier runs [generate.py](generate.py) to compare the rational data with three source files. It compiles each module in a clean tree with warnings as errors, checks the nine axiom reports, replays every module against its imports and then runs `leanchecker --fresh AuditQuartic`.

The arithmetic proof uses the prime number theorem from the port of [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/c39a751132c88b6e8080b74c74023fd95b3d8be0)
in [OpenAI's Lean 4.34.1 compatibility patch](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/patches/PrimeNumberTheoremAnd-lean4341.patch).
The [extractor](extract_pnt.py) validates the SHA-256 digest and writes ten entire new
files from the patch into a temporary build tree. No dependency
sources are redistributed here. The packing theorem uses only Mathlib and the local sources.
