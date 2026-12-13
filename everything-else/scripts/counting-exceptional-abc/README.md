# Checks for counting exceptional abc triples

[Paper](../../papers/counting-exceptional-abc.pdf) · [TeX](../../papers/counting-exceptional-abc.tex)

Max Lenarciak · dltviaggi.it · 13 December 2026

AI-assisted research draft. The included paper presents a conventional proof. Its numerical choice of the asymptotic packing input uses the companion draft *Spectral projections for packing cross-polytopes*, Sections 4–7 and 11. The general theorems use only the stated translative density hypothesis. Separate Lean work on single triples does not certify the counting or distinct-height results here.

Theorem 3 gives at least the cube root of the pair count in distinct heights up to a subexponential factor. Its proof uses an entropy estimate on the positive parts of differences in any ordered list of integer words. Corollary 5 compares the number of heights with the number of pairs that save on the larger square-root scale.

Theorem 6 attains the full logarithmic lower bound in multiplicative rank of the even summands. Theorem 9 produces simultaneous multiplicative independence of all entries across a smaller family. Theorem 10 permits an arbitrary prescribed divisor of the even summand under separate size and radical budgets. Corollary 12 optimizes the resulting height cost. In particular every sufficiently large prime ℓ has at least √ℓ triples with multiplicatively independent even summands a, each divisible by ℓ^⌊log log ℓ⌋, with c/rad(abc) ≥ √ℓ, log c ≤ (1/A + o(1))(log ℓ log log ℓ)² and all prime factors of bc at most (1 + o(1))log ℓ log log ℓ. This is a divisibility guarantee. It does not impose equality of valuations.

The factorial consequence on page eight gives at least exp(N/2) triples for every sufficiently large integer N, with N! dividing a, multiplicatively independent a, c/rad(abc) ≥ exp(N/2), log c ≤ (1/A + o(1))(N log N)² and all prime factors of bc in the interval (N, (1 + o(1))N log N].

## Files

- `check_abundance.py` requires Python 3.8 or newer and the standard library. It verifies both decimal comparisons using rational Taylor sums and tests signed prime exponents, the arithmetic surplus, reduction by common divisors and both cluster groupings on five finite examples. It checks toy congruences and the rational ratio condition `c/b <= 1+1/r`, which implies the real log interval bound with precision `1/r`. These examples need no asymptotic density hypothesis and do not test it.
- `test_words.py` checks the local entropy and total variation inequalities, including both telescoping steps on 2,510 binary splits from fifty ordered lists. This numerical test uses ordinary floating-point arithmetic.
- `check_divisors.py` exhaustively groups smooth pairs by congruence in the examples on page nine. It verifies the selected factorizations by integer arithmetic and the exponent matrix rank by rational elimination. The final three test moduli use a lower cap, including one case with no pairs. The examples illustrate the finite operations. They do not establish an asymptotic cutoff.
- `check.log`, `words.log` and `divisors.log` record the expected output. `SHA256SUMS` covers the files above and this README.

Verify the files and run the diagnostics from this directory.

```sh
sha256sum -c SHA256SUMS
python3 check_abundance.py | diff -u check.log -
python3 test_words.py | diff -u words.log -
python3 -B check_divisors.py | diff -u divisors.log -
```

Build with pdfLaTeX, including New TX fonts, microtype, mathtools and fancyhdr. Timestamps are fixed for the supplied build. Different TeX distributions may produce different PDF hashes.

```sh
cd ../../papers
export SOURCE_DATE_EPOCH=1797192000 FORCE_SOURCE_DATE=1
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error counting-exceptional-abc.tex
done
```

*stay kind, stay humble, stay curious. its a brave new world.*
