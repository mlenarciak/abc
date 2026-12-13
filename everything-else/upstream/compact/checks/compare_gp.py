"""Compare both exhaustive PARI runs with the compiled quartic search.

Give the C++ CSV, the original-family GP CSV and one or more logs
from extra_pairs.gp. The inclusive log ranges must partition 2..32768.
"""
import argparse
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
import re

from all_pairs import DIGEST, LIMIT, SUBSET, compare, count_pairs


def original(n):
    """Count primitive pairs with both entries coprime to 6."""
    mu = [0] * (n + 1)
    mu[1] = 1
    for d in range(1, n + 1):
        for j in range(2*d, n+1, d):
            mu[j] -= mu[d]
    total = 0
    for d in range(1, n+1):
        if gcd(d, 6) == 1:
            m = n // d
            a = m - m//2 - m//3 + m//6
            total += mu[d] * a * (a-1) // 2
    return total


def complement(n):
    return count_pairs(n) - original(n)


def parse_vector(line, size):
    values = json.loads(line)
    assert isinstance(values, list) and len(values) == size
    assert all(type(x) is int for x in values)
    return tuple(values)


def block(file):
    rows = []
    *body, last = file.read_text(encoding="ascii").splitlines()
    assert last.startswith("SUMMARY ")
    a, b, pairs, hits = parse_vector(last[8:], 4)
    assert 2 <= a <= b <= LIMIT
    for line in body:
        if line.startswith("pair "):
            row = parse_vector(line[5:], 5)
            r, v, *_ = row
            assert a <= r <= b and 0 < v < r and gcd(r, v) == 1
            assert gcd(r*v, 6) > 1
            rows.append(row)
        else:
            assert re.fullmatch(r"row \d+ pairs \d+ hits \d+", line), line
    assert hits == len(rows) and rows == sorted(rows)
    assert pairs == complement(b) - complement(a-1)
    return a, b, pairs, rows


def main():
    if not __debug__:
        raise SystemExit("Run the comparison without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiled", type=Path)
    parser.add_argument("subset", type=Path)
    parser.add_argument("logs", nargs="+", type=Path)
    args = parser.parse_args()
    output = args.compiled.read_bytes()
    subset = args.subset.read_bytes()
    assert sha256(subset).hexdigest() == SUBSET
    assert sha256(output).hexdigest() == DIGEST
    compare(output)
    rows = [tuple(map(int, row.split(b","))) for row in subset.splitlines()]
    assert len(rows) == 830 and all(gcd(r*v, 6) == 1 for r, v, *_ in rows)
    first, count = 2, original(LIMIT)
    print("Original GP", count, "pairs", len(rows), "hits")
    assert count == 54397479
    for a, b, pairs, hits in sorted(map(block, args.logs)):
        assert a == first
        print("Extra GP", a, b, pairs, "pairs", len(hits), "hits")
        first = b + 1
        count += pairs
        rows.extend(hits)
    assert first == LIMIT+1
    assert count == count_pairs(LIMIT) == 326387383
    data = "".join(",".join(map(str, row)) + "\n" for row in sorted(rows))
    assert data.encode("ascii") == output
    print("Exact match", count, "pairs", len(rows), "hits")


if __name__ == "__main__":
    main()
