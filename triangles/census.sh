#!/usr/bin/env bash
# Build the unrestricted census and reproduce both independent finite checks.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
out=$(mktemp -d "$PWD/.lake/census.XXXXXXXX")
flags=(-std=c++17 -O3 -Wall -Wextra -Wconversion)
if [[ ${OPENMP:-0} == 1 ]]; then
  flags+=(-fopenmp)
  export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
fi
"${CXX:-c++}" "${flags[@]}" arithmetic/census.cpp -o "$out/census"
"$out/census" | tee "$out/census.txt"
diff -u receipts/census.txt "$out/census.txt"
gp -q -f arithmetic/family.gp 2>&1 | tee "$out/family.txt"
diff -u receipts/family.txt "$out/family.txt"
echo PASS
