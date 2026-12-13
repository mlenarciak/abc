# Matrix comparisons and limits on alternative arguments

[Mathematical guide and papers](../../proofs/00h-comparison-and-rank.md) · [Lean entrypoint](ABCComparison.lean) · [Verification record](VERIFICATION.txt) · [Numerical tests](checks/)

The comparison graph includes [ABCCompact](../compact/ABCCompact.lean), [ABCStandalone](../direct/ABCStandalone.lean) and the modules here. For the signed theorem by itself the smaller [direct graph](../direct/README.md) suffices. The two graphs answer different questions. This one includes the two upstream abc theorems through the older transfer modules. The direct graph omits both.

## Map of the formal results

| Part | Representative checks | Scope |
|---|---|---|
| One determinant, many moduli | [ProbeVolume](ProbeVolume.lean), [ProbeReplacement](ProbeReplacement.lean), [TwoSidedVolume](TwoSidedVolume.lean), [PanelReplacement](PanelReplacement.lean) | The single-minor inequalities after row and column selection, invariance under rational changes, simultaneous divisibility, two-sided determinant with the specified blocks and representatives |
| Placewise low-rank approximation | [RatioArch](RatioArch.lean), [RatioFinite](RatioFinite.lean), [RatioBound](RatioBound.lean), [RatioLimit](RatioLimit.lean) | The entropy and limiting upper bounds over number fields |
| Strict improvement | [OverlapEnergy](OverlapEnergy.lean), [OverlapBound](OverlapBound.lean), [OverlapGlobal](OverlapGlobal.lean) | A loss from the two complementary blocks and strictness at finite height |
| Rational examples | [CyclicBits](CyclicBits.lean), [CyclicRank](CyclicRank.lean), [CyclicScale](CyclicScale.lean), [FiniteScale](FiniteScale.lean) | Arithmetic and rank identities, scalar estimates including the dimension-576 test |
| Alternative comparisons | [DecoderArithmetic](DecoderArithmetic.lean), [RankTransfer](RankTransfer.lean), [PriceMinors](PriceMinors.lean), [PriceTransfer](PriceTransfer.lean) | Costs and reductions for a fixed family of matrix views or integral blocks |
| Restrictions on comparisons | [PriceNoMenu](PriceNoMenu.lean), [ForkMenu](ForkMenu.lean), [CutRankLaw](CutRankLaw.lean), [WeightedTag](WeightedTag.lean), [CutSpectrum](CutSpectrum.lean) | Explicitly stated hypotheses on cuts, functions of ranks, or tags. The exclusions apply to those hypotheses |
| Stack and scalar bounds | [TangentStack](TangentStack.lean), [MomentMargin](MomentMargin.lean) | Lower bound for the stack functional and a scalar consequence of two moment hypotheses |

The full rational and varying-field constructions, the extremal remainder family, sign rigidity and half-rank integer minima have written proofs. The Lean files cover parts of those arguments. In particular the determinant and rank estimates leave a separate arithmetic construction problem if one wants to replace the geometric tensor theorem in the abc proof.

## Reproduction

Follow the [parent instructions](../README.md#reproduction-on-linux) at the same OpenAI and Mathlib pins. From this directory use

```sh
python3 -B ../verify.py --openai "$work/math" --mathlib "$work/mathlib4" --comparison --workers 2 --fresh
```

With Lean 4.34.1 this checks 772 modules, comprising 585 unmodified modules from OpenAI and 187 other files, including the generated changes to OpenAI's transport construction. The combined report includes 153 checks of declarations, 82 selected here. The kernel checks the statements with their exact hypotheses. An axiom print cannot tell whether a mathematical hypothesis has been discharged.

Run the 16 separate arithmetic checks with Python 3.11 or later and its standard library.

```sh
set -e
for test in checks/*.py
do
  python3 -B "$test"
done
```

* [panel_bounds](checks/panel_bounds.py) exercises content, overlap and the remainder construction.
* [check_rank_one](checks/check_rank_one.py), [finite_576](checks/finite_576.py), [cyclic_bases](checks/cyclic_bases.py), [conference_check](checks/conference_check.py) and [tapped_check](checks/tapped_check.py) test the constructions in Paper 00J.
* [check_rational_all](checks/check_rational_all.py), [check_sign_rigidity](checks/check_sign_rigidity.py) and [check_spread](checks/check_spread.py) exercise the rational ratios, rounding inequalities and finite-field identities in Paper 00K.
* The remaining scripts test variants of the constructions and the arithmetic hypotheses of proposed replacements. The [test transcript](CHECKS.txt) reports the actual ranges. No finite sweep alone proves an asymptotic or universal statement.
