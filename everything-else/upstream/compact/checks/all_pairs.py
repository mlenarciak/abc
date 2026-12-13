"""Reproduce the all-coprime box with a C++20 compiler and Python 3.11+."""

import argparse
import csv
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from math import gcd
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LIMIT = 32768
DIGEST = "c0d50d89371f9974332d42757205be2ffcd04c0e18e496317a948e8f262cb7d2"
SUBSET = "25a1b0cb36f748850f7aa0e014fffc54c3b9dc1b69808e9b59aea0ba9a9537cc"
EXPECTED = (14337, 14336, 71051694, 31071430177, 1649)


def count_pairs(limit):
    """Use Mobius inversion on the number of ordered-by-size pairs."""
    mu = [1] * (limit + 1)
    sieve = [True] * (limit + 1)
    for p in range(2, limit + 1):
        if sieve[p]:
            for i in range(p, limit + 1, p):
                sieve[i] = False
                mu[i] *= -1
            for i in range(p * p, limit + 1, p * p):
                mu[i] = 0

    result = 0
    for d in range(1, limit + 1):
        m = limit // d
        result += mu[d] * (m * (m - 1) // 2)
    return result


def power_ratio(row):
    r, _, j, d, _ = row
    return Fraction(r**63, (j*j*d)**8)


def compare(output):
    rows = [tuple(map(int, row)) for row in csv.reader(output.decode("ascii").splitlines())]
    assert len(rows) == 2734
    assert len({(r, s) for r, s, *_ in rows}) == len(rows)
    assert rows == sorted(rows)
    assert sum(h > 1 for *_, h in rows) == 1211
    assert sum(s == 1 for _, s, *_ in rows) == 210
    assert sum(r*s % 2 for r, s, *_ in rows) == 1696
    assert sum(r*s % 3 == 0 for r, s, *_ in rows) == 1329
    selected = b"".join(line for line, (r, s, *_) in zip(output.splitlines(keepends=True), rows)
                        if gcd(r*s, 6) == 1)
    assert sha256(selected).hexdigest() == SUBSET
    assert sum(r <= 1024 for r, *_ in rows) == 301
    for r, s, j, d, h in rows:
        assert 0 < s < r <= LIMIT and gcd(r, s) == 1
        assert d * h * h == r**4 + s**4
        assert (j*j*d)**8 < r**63
    assert max(rows, key=power_ratio) == EXPECTED
    assert sum(power_ratio(row) == power_ratio(EXPECTED) for row in rows) == 1
    assert Fraction(1854810, 1000)**16 < power_ratio(EXPECTED) < Fraction(1854811, 1000)**16
    strong = [(r, s) for r, s, j, d, _ in rows if (j*j*d)**5 < r**32]
    assert strong == [(43, 38), (81, 49), (1029, 29), (1331, 113), (14337, 14336)]
    counts = [sum((j*j*d)**m < r**(8*m-2) for r,_,j,d,_ in rows) for m in (8,4,3,2,1)]
    assert counts == [1628, 551, 280, 66, 0]
    assert sha256(output).hexdigest() == DIGEST
    print("Counts for losses 1/8, 1/4, 1/3, 1/2, 1", counts)
    print("Unique largest ratio at", EXPECTED, "strictly between 1854.810 and 1854.811")
    print("W < r^(16/5) at", strong)
    print("Row digest", DIGEST)


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", type=Path, help="optionally write the CSV to a new file")
    args = parser.parse_args()
    pairs = count_pairs(LIMIT)
    assert pairs == 326387383
    with TemporaryDirectory() as work:
        exe = Path(work) / "all_pairs"
        subprocess.run(["g++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror",
                        str(HERE / "all_pairs.cpp"), "-o", str(exe)], check=True)
        result = subprocess.run([exe, str(LIMIT)], capture_output=True, check=True)
    stats = result.stderr.decode("ascii").strip()
    print(stats)
    assert stats == f"limit {LIMIT} pairs {pairs} hits 2734"
    compare(result.stdout)
    if args.save:
        with args.save.open("xb") as file:
            file.write(result.stdout)


if __name__ == "__main__":
    main()
