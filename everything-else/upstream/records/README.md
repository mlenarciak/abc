# Quality records and prescribed multipliers

[Note 00L](../../proofs/00l-quality-and-switches.md) · [Paper](../../papers/quality-records-and-transcendental-exponents.pdf) · [Arithmetic](ABCRecords.lean) · [Full Lean proof](complete/ABCRecordsFull.lean) · [Combined verification](complete/VERIFICATION.txt)

For primitive positive triples $a+b=c$ put $P=\operatorname{rad}(abc)$. Given a positive integer $m$, what is the least $s_m$ for which $c\le m P^{s_m}$ holds for every triple?

* [IntegerMultiplier](../advances/IntegerMultiplier.lean) proves attainment, the least-exponent property and transcendence using the effective inequality and Gelfond–Schneider.
* [DyadicSeed](DyadicSeed.lean) gives an explicit starting triple and a finite list determined by $m$. Raising both odd terms to a power of two amplifies the ratio of the even term to the radical. For $m>1024$, the [Bonse example](https://arxiv.org/pdf/1409.2974#page=22) gives $s_m>1+735000000/\max(m,108780000000)$.
* [RecordLimits](RecordLimits.lean) proves that the optimal multiplier at $s_m$ is $m$, and proves convergence to one. The strict decrease is `Dyadic.strict`.
* [AllTies](AllTies.lean) covers every nonintegral exponent above one, even when the triples do not maximize the score. If two distinct numerical pairs $(P,c)$ tie, the exponent and score are transcendental and no third pair has that score.

The [combined proof](complete/README.md) supplies four exponentials and verifies uniqueness and ties with Lean’s standard axioms. The [smaller check](VERIFICATION.txt) of 659 modules instead uses `ABCHeight.Direct.Four` as a named hypothesis. See the [654-module deduction](../switches/README.md) and [OpenAI's four exponentials theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/FourExponentials.lean#L30-L35). The cutoff, the lower bound and convergence are independent of this extra input. No computation identifies the maximizing triple.

## Reproduction

Complete the [Linux setup](../README.md#reproduction-on-linux) through the Mathlib cache step. From `upstream/` run

```sh
python3 -B -u verify.py --records --openai "$work/math" --mathlib "$work/mathlib4" --workers 2 --fresh
python3 -B records/dyadic.py
```

The [source manifest](sources.json) includes 519 unchanged OpenAI files. The [check script](dyadic.py) uses integers and rational intervals to reproduce the seed and both cutoff comparisons. The smaller [filiform bound](../filiform/README.md) uses its own Lean proof. The interval algorithm and the examples at integral exponents are written arguments in the paper.
