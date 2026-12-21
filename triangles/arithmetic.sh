#!/usr/bin/env bash
cd "$(dirname "$0")" || exit 1
set -euo pipefail
for f in triangles sharp powers descent recurrence density prescribed; do
  echo "Testing check_$f.py"
  if [[ "$f" == "sharp" ]]; then python3 -E -B "arithmetic/check_$f.py" 1000
  else python3 -E -B "arithmetic/check_$f.py"; fi
done
