# Compact and asymmetric estimates for effective abc

[Results and proofs](../../proofs/00d-asymmetric-radical-bounds.md) · [Lean endpoints](ABCCompact.lean) · [Verification record](VERIFICATION.txt)

## Reproduction

Follow the [Linux setup](../README.md) and add `--compact` to the verification command from the `upstream` directory.

```sh
python3 -B -u verify.py --compact --openai "$work/math" --mathlib "$work/mathlib4" --workers 2
```

The compact and [earlier refined](../refinements/README.md) schedules define different versions of some declarations. Build them in separate runs. Both include the [direct transfer](../ABCChecked.lean) and share the same 585 unmodified modules from OpenAI's [pinned proof](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC).

This build has 130 local modules, including the 28 direct modules, [GeometricBox](../refinements/GeometricBox.lean), 54 files in this directory and 47 generated units. The [generator](../refinements/digit_sources.py) redirects the affected imports and declarations, applies [the compact changes](digits.patch) in a temporary directory, then checks the result against the expected SHA-256 digest. The two patch sets are alternatives. The [source tree](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) is left unchanged. This work adapts OpenAI's count, certificate, height and transport arguments under the [Apache License 2.0](../refinements/LICENSE-openai).

The verifier checks 16 endpoint reports in [ABCChecked](../ABCChecked.lean) and 47 in [ABCCompact](ABCCompact.lean). It checks the complete module list against Lean's kernel replay output. The optional `--fresh` command also replays from an empty environment, including Mathlib, with the same Lean kernel. The [verification record](VERIFICATION.txt) includes both successful replays of the 715-module build.

## Reading the proofs

* **[00D](../../papers/asymmetric-radical-bounds.pdf)** gives different vanishing orders to the three directions. See the [finite Laplace estimate](AsymLaplace.lean), [two tails](AsymRates.lean), [symmetry](AsymTicketBudget.lean), [count](AsymCount.lean), [affine specialization](AsymRestore.lean), [integer probes](AsymForm.lean), [certificates](AsymCert.lean), [comparison](AsymGain.lean) and [one-target contradiction](AsymRate.lean). The [unconditional bound](ABCAsymmetric.lean) implies the [smooth case](AsymSmooth.lean), [pointwise estimates](AsymDefect.lean), [square divisors](AsymKernel.lean) and [benchmark](AsymBenchmark.lean).
* **[00E](../../papers/two-degrees.pdf)** uses distinct degrees for energy and multiplicity. See [the count](ShiftCount.lean), [nominal degree](ShiftNominal.lean), [split](ShiftedSplit.lean), [certificate](ShiftCert.lean), [degree costs](ShiftCost.lean), [one-target construction](ShiftTarget.lean) and [general bound](ShiftABC.lean). The [optimization](ShiftOptimal.lean) applies only to the stated schedule. Applications cover [power sums](ShiftPowerKernel.lean), [quartic weights](ShiftQuartic.lean), [pointwise bounds](ShiftDefect.lean), [the benchmark and original family](ShiftSearch.lean) and [all coprime pairs](ShiftFullSearch.lean).
* **[00F](../../papers/compact-height-schedule.pdf)** chooses the [digit channels](DigitChannels.lean), [degree and height](DigitParameters.lean) and [transport schedule](DigitSchedule.lean). The [cost comparison](ChannelCost.lean) is two-sided. The [channel](DigitBarriers.lean), [price](PriceFloor.lean) and [funding](FundingFloor.lean) inequalities concern the hypotheses in those files.

## Independent checks

From `upstream/compact/checks` run the following commands with no pre-existing `all-32768.csv`. PARI reads `all-32768.csv` in the current directory.

```sh
python3 -B asymmetric_check.py
python3 -B nominal_check.py
python3 -B check_digits.py
python3 -B all_pairs.py --save all-32768.csv
gp -fq -s 256M all_pairs.gp </dev/null
```

The first three programs use only Python 3.11 or newer. [The fourth](checks/all_pairs.py) compiles [a C++20 program](checks/all_pairs.cpp) with g++ and unsigned 128-bit arithmetic. It checks the count independently using Möbius inversion, the digest of the complete output and its restriction to [the original family](../refinements/README.md). [PARI/GP](checks/all_pairs.gp) factors all reported hits and enumerates all 318,963 coprime pairs through 1024 from scratch. The final line should report 318,963 short pairs, 301 short hits and 2,734 full hit rows checked.

### Independent enumeration

PARI/GP and C++ agree on all **326,387,383** coprime pairs. The [original family](../refinements/checks/quartic_box.gp) accounts for 54,397,479 pairs and 830 hits. The [complement](checks/extra_pairs.gp), with $\gcd(rv,6)>1$, adds 271,989,904 pairs and 1,904 hits. The [comparison](checks/compare_gp.py) uses Möbius inversion for the number of inputs in each range and matches the sorted output byte for byte. See the [run record](checks/compare_gp.txt).

To repeat the full cross-check, start from the compiled CSV above. Use fresh output filenames. The PARI runs can take many hours. The first run here writes CSV directly. For the recorded check we ran that search in blocks and converted its hit lists to the same CSV format.

```sh
set -eu
gp -fq -s 256M ../../refinements/checks/quartic_box.gp </dev/null > odd.csv
for span in 2-18919 18920-26755 26756-32768
do
  lo=${span%-*}
  hi=${span#*-}
  printf '%s\n' "iferr(scan($lo,$hi),E,print(E);quit(1));" 'quit(0);' |
    gp -fq -s 256M extra_pairs.gp > "extra-$span.log"
done
python3 -B compare_gp.py all-32768.csv odd.csv \
  extra-2-18919.log extra-18920-26755.log extra-26756-32768.log
```

The output of the compiled enumeration consists of 2,734 ASCII rows `r,v,J,D,h` in order with one LF per row. The SHA-256 digest is `c0d50d89371f9974332d42757205be2ffcd04c0e18e496317a948e8f262cb7d2`. This is a finite computation outside the Lean proof.

If an odd prime divides $r^4+v^4$ on a coprime pair then $v/r$ has order eight modulo that prime. The sieve visits all four roots for each such prime up to $(2\cdot32768^4)^{1/3}$. The factor 2 occurs exactly once when both inputs are odd. After removing the small factors, at most two primes counted with multiplicity can remain. A square test recovers any remaining square part. Integer comparisons correct the initial floating point square root. In the product of radicals of $r,v,r-v,r+v$, the only possible duplicated prime is 2 when both inputs are odd. For each row the program finds the largest integer $w$ with $w^8<r^{63}$ using 1024-bit arithmetic. The inner loop compares $J^2$ to $\lfloor w/D\rfloor$.
