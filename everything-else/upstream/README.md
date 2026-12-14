# Building the abc applications with the published proofs

[Main paper](../papers/effective-abc-and-the-mordell-benchmark.pdf) · [Endpoint theorems](ABCChecked.lean) · [Verification record](VERIFICATION.txt)

The two inputs are OpenAI's [classical inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean#L46-L56) and [strict logarithmic bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L24-L29). See also the [published scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/383.md). The verifier follows the imports of the actual proof modules. It uses no files from the challenge statement directory.

Add `--refined` to include the [smaller cutoffs](refinements/README.md), their [endpoint theorems](refinements/ABCRefined.lean) and [verification record](refinements/VERIFICATION.txt). This uses the same pins and checks all the direct transfers as well.

Use `--compact` for the [asymmetric count and two-degree method](compact/README.md), their [endpoint theorems](compact/ABCCompact.lean) and [verification record](compact/VERIFICATION.txt). This includes the direct transfers. Run the two parameter variants separately.

Use `--direct` for the [624-module derivation](direct/README.md) of signed integer abc from the shifted estimate. This graph omits both upstream main theorem modules and derives its results using the underlying polynomial and tensor theorems. See [the comparison step](../proofs/00g-from-local-savings-to-integer-abc.md).

Use `--comparison` for [ordinary determinants and sharp rank bounds](comparison/README.md), including the compact and standalone derivations and the older transfers. Its [entrypoint](comparison/ABCComparison.lean) lists the additional statements.

Use `--optimal` for the [optimal multiplier](optimal/README.md). It builds on the direct derivation and recovers the original effective specification using the smaller cutoff.

Use `--switches` for [quality records and changes of winning pair](switches/README.md). It checks Gelfond–Schneider. Use [`--records`](records/README.md) for all prescribed integer multipliers, the new dyadic estimate and arbitrary ties at nonintegral exponents above one. In that shorter build, four exponentials is an explicit hypothesis. The [combined proof](records/complete/README.md) supplies it and checks all six final statements.

For [sharp width](width/README.md) use `--width`. The [finite-list version](choice/README.md) uses `--choice` and includes the width proof. The two shorter graphs each use 247 OpenAI modules.

Use `--advances` for [clipped counts, moving square divisors and Witt carries](advances/README.md). This adds 65 modules to the quality-record proofs.

For [smaller integer cutoffs](../proofs/00t-smaller-integer-abc-cutoffs.md), choose one of [`--jet`](jet/README.md), [`--mixed`](mixed/README.md), [`--bezout`](bezout/README.md), [`--widecap`](widecap/README.md) or [`--filiform`](filiform/README.md). These variants use different parameters in some modules with the same name. The manifests select the appropriate version and the verifier builds each graph in a separate directory. [MomentThreshold](moments/README.md) is a standalone Mathlib proof.

Use [`--rigidity`](rigidity/README.md) for the exact integer orbit size and [`--packing`](packing/README.md) for a separate construction of large abc ratios. The packing proof uses the prime number theorem from a pinned compatibility patch. Its arithmetic constant is 6.78891681. [Three later papers](../proofs/00z-large-abc-ratios.md) give written proofs with stronger estimates.

The [degree region for inverse Witt units](witt/frontier/README.md) has a standalone proof in nine modules. The [mixed degree theorem](witt/mixed/README.md) classifies all leading tuples through four slots, with longer lists in characteristics two and three. A [longer derivation](witt/region/README.md) includes scalar separation. [Three shifts](witt/length/README.md) gives a necessary exponential length for the auxiliary polynomial. [Amplitude descent](witt/descent/README.md) improves the two length estimates. Earlier notes establish the [sharp sum bound](witt/README.md) and [rounding cutoff](witt/rounding/README.md).

## Reproduction on Linux

Start in this directory with Git, Python 3.11 or newer and the official Lean 4.34.1 distribution including Lake and `leanchecker`. With Elan, this directory's `lean-toolchain` selects that version. Use separate clean checkouts so the existing 4.32 catalog stays intact.

```sh
set -eu
work=$(mktemp -d)
git init -q "$work/math"
git -C "$work/math" fetch --depth 1 https://github.com/openai/math.git 0a7d702ba75db81ba09de7600adeefcd637588c1
git -C "$work/math" checkout --detach FETCH_HEAD
git clone --branch v4.34.1 --depth 1 https://github.com/leanprover-community/mathlib4.git "$work/mathlib4"
(cd "$work/mathlib4" && lake exe cache get)
python3 -B -u verify.py --openai "$work/math" --mathlib "$work/mathlib4" --workers 3
```

The [direct verification record](VERIFICATION.txt) includes a successful empty-environment replay of `ABCChecked`. This was a separate run of `leanchecker --verbose --fresh ABCChecked` on the same 613 compiled modules, with all 613 sources checked against the manifest. It uses the Lean kernel used in compilation. The [refinement record](refinements/VERIFICATION.txt) reports the checks for the larger graph separately.

The check prints a summary to standard output and progress on standard error. Add `--fresh` to replay the aggregate from an empty environment as well. This goes through **all imports including Mathlib** and can take substantially longer. To keep peak memory down, use `--workers 1`. The two source dependencies remain under `$work` for repeated checks. The script compiles into a separate temporary directory each time.

### What gets verified

1. [`verify.py`](verify.py) checks the selected Lean compiler, both Git revisions and the eight Mathlib dependency revisions against the upstream manifest. It checks the SHA-256 digest of the 585 OpenAI source files in module-name order. Use the official Mathlib cache or a trusted local build at the same pins.
2. It builds source files in dependency order with `-DwarningAsError=true`, adding `-DautoImplicit=false` for the upstream project as in its [Lake configuration](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lakefile.lean#L6-L10). Mathlib and the Lean libraries are the only prebuilt dependencies. The local modules are the sources in this directory and the required imports under [lean](../lean).
3. It checks the axiom reports at the endpoints. Every reported axiom must belong to `propext`, `Classical.choice` and `Quot.sound`. The verifier fails if any of the listed endpoint reports are missing.
4. It runs `leanchecker --verbose` and checks that every expected project and OpenAI module appears in the replay list. This rechecks each module's declarations against its imports using the Lean kernel. The optional empty-environment replay uses the same kernel. These tests cover the formal statements. The numerical box count and manuscript exposition have separate checks.

## Where the assumptions are discharged

* [OAIClassicalBridge](OAIClassicalBridge.lean) instantiates the [prime-product convention](../lean/PrimeFactorABC.lean), then uses LANA's [signed transfer](../lean/Iut/Abc/Classical.lean). It gives benchmark finiteness through [the original equivalence](../lean/TwoNormsBenchmark.lean).
* [OAIHeightBridge](OAIHeightBridge.lean) instantiates the [numerical threshold](../lean/BenchmarkEffective.lean) directly with the published logarithmic theorem. It bounds all qualifying square divisors.
* [ABCChecked](ABCChecked.lean) specializes the original [quartic endpoint](../lean/WeightedEndpoint.lean), gives the moving-kernel inequality and proves the finite searches agree with their mathematical predicates.

The [archived catalog build](../scripts/verify_all.py) checks the repository's 4.32 sources separately. It stops at the typed inputs in `PrimeFactorABC.Uniform` and `TwoNorms.Benchmark.LogRadicalBound`. Use the 4.34.1 build above to follow each result through to the published proof.
