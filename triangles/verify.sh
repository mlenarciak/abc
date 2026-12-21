#!/usr/bin/env bash
# Build every included module from source, then replay theorem dependencies.
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
if [[ $# -gt 1 || ( $# -eq 1 && "$1" != "--statements" ) ]]; then
  echo 'Usage: bash verify.sh [--statements]' >&2
  exit 2
fi
# In statement mode only the Lean printout goes to stdout.
if [[ $# -eq 1 ]]; then
  exec 3>&1 1>&2
fi
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
ulimit -c 0
expected=81a5d257c8e410db227a6665ed08f64fea08e997
core=${MATHLIB_DIR:-"$root/.lake/packages/mathlib"}
if [[ ! -d "$core/.lake/build/lib/lean/Mathlib" ]]; then
  echo 'A built mathlib is required. See README.md for the two setup options.' >&2
  exit 1
fi
core=$(cd "$core" && pwd -P)
actual=$(git -C "$core" rev-parse HEAD)
if [[ "$actual" != "$expected" ]]; then
  echo "Expected mathlib $expected, found $actual" >&2
  exit 1
fi
version=$(lean --version)
echo "$version"
if [[ "$version" != "Lean (version 4.32.0,"* ]]; then
  echo 'Use Lean 4.32.0 as pinned in lean-toolchain.' >&2
  exit 1
fi
echo "mathlib $actual"
mkdir -p .lake
out=$(mktemp -d "$root/.lake/verify.XXXXXXXX")
export LEAN_PATH="$out:$core/.lake/build/lib/lean"
for lib in "$core"/../*/.lake/build/lib/lean "$core"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$lib" && "$lib" != "$core/.lake/build/lib/lean" ]]; then
    export LEAN_PATH="$LEAN_PATH:$lib"
  fi
done
modules=(
  Iut.Abc.Classical
  Triangle
  TriangleForward
  Reverse
  Equivalence
  Pythagorean
  FreshFactor
  TriangleKernel
  PythagoreanABCTransfer
  PythagoreanABC
  PythagoreanABCEndpoint
  Carrier
  PythSupport
  QuadraticWitness
  PowerWitness
  TriangleArticle
  PowerForward
  TriangleComparisons
  TriangleLog
  SharpTriangle
  TriangleExceptions
  TriangleCensus
  TriangleSupport
  PowerCoordinates
  PowerTransfer
  PowerEquivalence
  SquareClasses
  SquareDescent
  FourMarkExclusion
  ThreeCofactors
  LocalSieve
  MinimumTables
  CubicClasses
  CubicMinimum
  PowerEndpoint
  SquareRecurrence
  TriangleSums
  CountingTools
  SumCoordinates
  LatticeCount
  ConicGap
  ConicChord
  ConicCount
  TriangleDensity
  LegPowers
  LegCost
  PrescribedTransfer
  CyclotomicParts
  PrescribedOrders
  PrescribedSupport
  PrescribedABC
  SmallResidues
  PrescribedGrowth
  TriangleScale
  ComparisonConstants
  TriangleExcess
  TriangleSubcritical
  SquareTripling
  TriangleLower
  TrianglePowers
  LogisticMean
  TriangleAudit
)
cd lean
for module in "${modules[@]}"; do
  base=${module//.//}
  echo "Building $module"
  mkdir -p "$out/$(dirname "$base")"
  lean -DwarningAsError=true -o "$out/$base.olean" "$base.lean"
  leanchecker --verbose "$module"
done
echo "Verified ${#modules[@]} modules. Checking the theorem dependencies."
lean -DwarningAsError=true --run CheckClosure.lean
if [[ $# -eq 1 ]]; then
  lean -DwarningAsError=true ../Statements.lean >&3
fi
