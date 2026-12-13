# Quality records and switches of winning pair

[Note 00L](../../proofs/00l-quality-and-switches.md) · [Paper](../../papers/quality-records-and-transcendental-exponents.pdf) · [Endpoint checks](ABCChanges.lean) · [Transcript](VERIFICATION.txt)

Start with [the pinned dependencies](../README.md#reproduction-on-linux). In the `upstream` directory use

```sh
python3 -B -u verify.py --openai "$work/math" --mathlib "$work/mathlib4" --workers 2 --switches --fresh
```

The [source manifest](sources.json) pins 654 modules. All 637 sources in the [optimal multiplier proof](../optimal/README.md) are unchanged. The additional 17 modules here consist of the eleven-file Gelfond–Schneider proof, five arithmetic files and an aggregate for the axiom audit. There are 55 checked reports across the three entrypoints.

## Arithmetic and hypotheses

| File | Result |
|---|---|
| [LargeQuotient](LargeQuotient.lean) | Unbounded ratios and exclusion of every fixed height near exponent one |
| [TranscendentalTie](TranscendentalTie.lean) | A change of winning pair at an exponent strictly between one and two requires a transcendental exponent |
| [Switches](Switches.lean) | Finitely many changes on a compact interval above one, infinitely many approaching one |
| [SquarefreeLogs](SquarefreeLogs.lean) | Independence of two radical ratios. At a switch strictly between one and two, exactly two pairs win, given four exponentials |
| [Quality](Quality.lean) | The highest quality is attained and transcendental. Equal quality forces equal numerical data, and the multiplier at a switch is transcendental, given four exponentials |

`ABCHeight.Direct.Four` states the two-by-two four exponentials result. It occurs as an explicit premise in `algebraic_pair`, `same_quality`, `unique_quality_record`, `switch_value`, `no_three` and `exactly_two`. See [OpenAI's four exponentials proof](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/FourExponentials.lean#L30-L35) for the corresponding external theorem. The 654-file graph keeps that proof separate. The additional results on prescribed integers in the paper go beyond this graph. The assertions on all nonintegral exponents, the nine equal scores at exponent two and the interval algorithm have written proofs in the paper.

## Gelfond–Schneider sources

The port is derived from Michail Karatarakis's [modular development](https://github.com/mkaratarakis/mathlib4/tree/9710b82b966813f7664819bc5d25b82d209a05e7/Mathlib/NumberTheory/Transcendental/GelfondSchneider), under [Apache 2.0](LICENSE-karatarakis.txt). Source headers identify the port. [HilbertSiegel](HilbertSiegel.lean) extracts lemmas of [Mathlib's House module](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/NumberField/House.lean) into a separate namespace and exposes the estimate's constant. [HilbertJets](HilbertJets.lean) adapts the analytic auxiliary lemmas, reusing those now in Mathlib.

| Original stem | Port |
|---|---|
| `MainAlg` | [HilbertAlg](HilbertAlg.lean) |
| `MainAlgSetup` | [HilbertAlgSetup](HilbertAlgSetup.lean) |
| `MainOrder` | [HilbertOrder](HilbertOrder.lean) |
| `MainAnalytic` | [HilbertAnalytic](HilbertAnalytic.lean) |
| `MainPostAnalytic` | [HilbertPostAnalytic](HilbertPostAnalytic.lean) |
| `MainAnalyticBounds` | [HilbertAnalyticBounds](HilbertAnalyticBounds.lean) |
| `MainHol` | [HilbertHol](HilbertHol.lean) |
| `MainBounds` | [HilbertBounds](HilbertBounds.lean) |
| `statement` | [HilbertSeventh](HilbertSeventh.lean) |

The final declaration is `Setup.gelfondSchneider`. The axiom report for this theorem, like those for the arithmetic reductions, contains only `propext`, `Classical.choice` and `Quot.sound`.
