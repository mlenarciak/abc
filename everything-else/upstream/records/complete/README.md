# Quality records with four exponentials

[Lean statements](ABCRecordsFull.lean) · [Verification](VERIFICATION.txt) · [Arithmetic argument](../README.md) · [Paper](../../../papers/quality-records-and-transcendental-exponents.pdf)

Each primitive positive triple $a+b=c$ has a pair $(P,c)$ with $P=\operatorname{rad}(abc)$. The score at exponent $s$ is $c/P^s$.

[ABCRecordsFull](ABCRecordsFull.lean) applies [OpenAI's proof of four exponentials](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/FourExponentials.lean#L30-L35) to the arithmetic deductions. Its conclusions have no four exponentials hypothesis. The [main integer abc proof](../../../../lean/IntegerABC.lean) is separate and does not use this result.

| Lean result in `ABCHeight.Direct.Records` | Conclusion |
| --- | --- |
| `prescribed`, `inverse` | For each integer $m\ge1$, the least $s$ with $c\le mP^s$ is transcendental. Exactly one pair attains it. The proof gives a strict lower bound and finite search range. |
| `quality_winner`, `equal_quality` | The highest quality is attained. Equal qualities imply equal pairs, even below the maximum. |
| `tie` | At a nonintegral $s>1$, if two different pairs have the same score, both $s$ and that score are transcendental. No third pair shares the score. |

Uniqueness concerns the numerical pair. For example $1+12=4+9=13$ has two different decompositions with pair $(78,13)$. The formal results do not compute the record.

## What changes in the sources

The [verifier](check.py) uses the [same pinned checkouts](../../README.md#reproduction-on-linux) as the other proofs. It checks hashes for 4,807 source modules in the four exponentials proof, adapts seven files in a temporary directory to fit the build in memory, then checks the adjusted hashes. All replacements are listed in `adjust`.

* In [Geo/Katz/Fiber](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Geo/Katz/Fiber.lean#L76-L84), [KatzBridge.inc](KatzBridge.inc) splits the proof of a private lemma into changes of coefficients and reindexing.
* In [Deep/Absolute/PPOmegaAction](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/Absolute/PPOmegaAction.lean#L68-L97), the build omits two unused lemmas, `trunc_preserves` and `snTruncate_zero`, and the latter's private helper. [ComparisonProof](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Deep/Absolute/ComparisonProof.lean#L19-L131) already proves and uses the versions for transported maps. The modified file has fewer declarations than the original.
* [ProjectiveBridge.inc](ProjectiveBridge.inc) splits the proof of `openView_snJ` in `Deep.Absolute.PPProjective` into comparisons using heterogeneous equality.
* [ReflectBridge.inc](ReflectBridge.inc) and [RelayBridge.inc](RelayBridge.inc) name the identity between two definitionally equal descriptions of the coefficients in `Deep.Relative.Reflect` and `Deep.Frob.RelayEval`. They use it explicitly in intermediate lemmas.
* [MixedLogBridge.inc](MixedLogBridge.inc) separates a map and the intermediate equalities in `Geo.Deligne.MixedLog` before specializing them.
* [UnitBridge.inc](UnitBridge.inc) separates the transport of a series map from evaluation on a logarithmic class in the proof of `witness_unit` in `Deep.Absolute.UnitComparison`.

The [four exponentials statement and its proof file](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/FourExponentials.lean) are unchanged. The source excerpts in the adapted files are from OpenAI's proof under the [Apache 2.0 license](../../../../lean/LICENSE-openai).

The verifier combines this graph with the [659-module arithmetic proof](../sources.json). All 176 shared files must agree. Two more imports need attention because different file paths declare the same names. `ABC.Transport.BoxBoundary` uses `Transcendence.Shared.AGL.Tile`, and `ABC.Transport.HermiteMatrix` uses `Transcendence.Exponential.ME.Hermite`, both already in the larger proof. The combined build omits the duplicate tile and Hermite files and a redundant import of `Drive.AGL`. With the entry point, this gives $4807+659-176-3+1=5288$ project modules.

## Reproduction

From `everything-else/upstream`, after the [Linux setup](../../README.md#reproduction-on-linux), run

```sh
python3 -B records/complete/check.py --openai "$work/math" --sources
python3 -B -u records/complete/check.py --openai "$work/math" --mathlib "$work/mathlib4"
```

The first command checks source hashes. The second runs a clean build with warnings as errors, checks the six axiom reports and uses Lean’s kernel to replay the declarations. It uses one compiler process by default. Allow substantial memory, disk space and time.

The [verification record](VERIFICATION.txt) describes the completed check, which reused compiled files after matching the source manifests. Stock `leanchecker --verbose` replayed 141 modules. For the other 5,147 modules, [ReplayModules.lean](ReplayModules.lean) reads all parts of each target, including private proofs. It uses [the compiler’s visibility for imported modules](https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/Lean/Elab/Import.lean#L141-L164) and calls the same kernel replay function as [LeanChecker](https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/LeanChecker.lean#L11-L38). Loading every imported private definition made some comparisons impractical on the test machine.

The [659-module check](../README.md#reproduction) verifies the arithmetic with four exponentials as an explicit premise.

Max Lenarciak · [dltviaggi.it](https://dltviaggi.it) · AI-assisted research draft
