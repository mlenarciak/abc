# Integer abc from the shifted estimate

[Note 00G](../../proofs/00g-from-local-savings-to-integer-abc.md) · [Paper](../../papers/from-local-savings-to-integer-abc.pdf) · [Lean endpoints](ABCStandalone.lean) · [Replay record](VERIFICATION.txt)

This version derives the signed integer theorem and the moving-square result with no appeal to the classical or effective abc theorem as a black box. The proof uses [OpenAI's lower-level comparison and polynomial arguments](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1). It uses the two-degree estimate and the asymmetric estimates from [00D–F](../compact/README.md).

First follow the [installation instructions](../README.md#reproduction-on-linux). From the `upstream` directory, with those paths set, use

```sh
python3 -B -u verify.py --openai "$work/math" --mathlib "$work/mathlib4" --workers 2 --direct --fresh
```

The [manifest](sources.json) fixes the SHA-256 digest of every project source, including generated files, by Lean module name. Of the 624 project modules, 515 are unmodified OpenAI modules, 47 are [adapted transport modules](../compact/README.md) and 62 are other modules including the LANA statements. The checker rejects either upstream abc main file, either local bridge or the application aggregate `ABCChecked` in this graph. All project sources match the separately assembled offline build byte for byte. The transcript here is from that build.

The verification compiles with warnings treated as errors, checks the axioms of eight theorems and compares the import graph with the list of modules replayed by Lean's kernel. The additional `--fresh` check includes imported declarations such as Mathlib. Both checks use the same Lean 4.34.1 kernel.
