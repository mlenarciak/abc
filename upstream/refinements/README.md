# Checking the quantitative refinements

[Statements and scope](../../proofs/00a-refining-effective-abc.md) · [Endpoint checklist](ABCRefined.lean) · [Verification record](VERIFICATION.txt)

Start with the exact two checkouts in the [parent instructions](../README.md). From `upstream/` run

```sh
python3 -B -u verify.py --openai "$work/math" --mathlib "$work/mathlib4" --workers 2 --refined
```

This includes the original direct transfer. The verified source graph comprises **585 unmodified OpenAI modules, 28 direct application modules, 32 additional Lean sources and 47 generated variants**. The aggregate prints 16 reports from [ABCChecked](../ABCChecked.lean) and 39 from [ABCRefined](ABCRefined.lean). Each must use only the standard axioms. The verifier checks the module list against the actual replay output. The optional `--fresh` uses the same Lean kernel starting from an empty environment and can take considerably longer. See the [toolchain and dependency notes](../README.md) for what is trusted.

## Map of the proof

* [Original parameters](OptimalCaseHeight.lean), [comparison](OptimalTower.lean), [inversion](LogHeightDefect.lean). The least feasible parameters solve a constrained problem inside the published proof.
* [Finite recursion](GeometricBox.lean), [exponential estimates](GeometricRates.lean), [test budget](GeometricBudget.lean), [count](SignedCount.lean) and [specialization](SignedSpecialize.lean). [QuadraticEnvelope](QuadraticEnvelope.lean) solves the continuous optimization problem in [Paper 00B](../../papers/geometric-stop-losses.pdf).
* [Degree allowance](WideForm.lean), [certificate](WideCert.lean), [valuation-one term](WideProbe.lean), [one-target construction](WideTarget.lean) and [radical inequality](WideSigned.lean). For the smooth case the code uses a slightly stronger condition than necessary in the convenience lemma in [Confirmed](Confirmed.lean). The numerical cutoffs in [RefinedABC](RefinedABC.lean) use the underlying inequality directly.
* [Digit parameters](DigitParameters.lean), [linear degree bound](LinearCertificate.lean), [transport schedule](DigitSchedule.lean), [restriction within the funding assumptions](FundingFloor.lean) and [tower comparisons](NumericalTowers.lean) support [Paper 00C](../../papers/smaller-digits.pdf).
* [Two powers](PowerMass.lean), [quartic specialization](QuarticMass.lean), [logarithmic lengths](MasterLength.lean), [pointwise estimates](RefinedDefect.lean), [kernel inequalities](RefinedKernel.lean) and [finite searches](RefinedSearch.lean) give the applications in [Paper 00A](../../papers/refining-effective-abc.pdf).

## Source modifications

The [generator](digit_sources.py) reads the [pinned Lean tree](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC) and checks a digest of its inputs. It moves the affected declarations into the `DigitTransport` namespace, redirects imports of the affected files and applies the [mathematical edits](digits.patch). It checks the resulting SHA-256 digest before the generated sources are compiled in a temporary directory. The base checkout is left untouched. Arguments using `import all` refer to internal lemmas in this specific revision.

The adapted Lean sources and the source patch are distributed under the [Apache License 2.0](LICENSE-openai). The upstream construction is by OpenAI. Changes include the parameter choices, directional counts, degree allowances, transport costs and the resulting inequalities. See the [upstream repository](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) for the full original work.

## Independent arithmetic checks

From `upstream/refinements/checks/` run

```sh
python3 -B thresholds.py
python3 -B geometric_check.py
python3 -B check_digits.py
python3 -B quartic_box.py --save cpp.csv
gp -fq quartic_box.gp > gp.csv
cmp cpp.csv gp.csv
```

Use new output filenames. The first three scripts need only Python 3.11 or newer. [The large box check](checks/quartic_box.py) also needs g++ with C++20 and unsigned 128-bit arithmetic on a 64-bit Linux system. It takes about 0.7 GiB for its two main arrays. The [GP comparison](checks/quartic_box.gp) can take hours. For a smaller check compare the two programs on the range through 2000 by setting the GP limit and passing 2000 to the [compiled sieve](checks/quartic_sieve.cpp) directly.

The rows are plain ASCII decimal integers `r,z,J,D,y` in order, comma separated, one LF per row. The full digest is `25a1b0cb36f748850f7aa0e014fffc54c3b9dc1b69808e9b59aea0ba9a9537cc`. An independent PARI/GP enumeration in blocks covered all 54,397,479 admissible pairs through 32768. Its 830 rows matched the compiled result byte for byte. The finite computation is an experiment reproducible separately from the Lean theorems.

For coprime odd inputs every odd prime dividing $r^4+z^4$ is $1\bmod 8$, since $r/z$ has order eight. The sieve visits the four roots at each possible prime through $32768^{4/3}$. After dividing out those primes, at most two prime factors with multiplicity can remain in $(r^4+z^4)/2$. An integer square test therefore recovers the last possible square factor. The square root is corrected with integer comparisons. For each row the program finds the largest integer $w$ with $w^8<r^{63}$ by binary search. All intermediate powers are at most $2^{960}$, within the 1024-bit array. The inner loop compares $J^2$ to $\lfloor w/D\rfloor$ without forming the larger product.
