"""Verify the squarefree cofactor bound for the actual exponent 739."""

import argparse
import math
import os
import subprocess
import tempfile
from pathlib import Path

from benchmark_kernel_483 import direct, require, run


INTERVALS = (
    (10**17, (103826150689, 362307068, 21766958, 0, 0)),
    (10**18, (934435475110, 3260767932, 195931706, 0, 0)),
    (3 * 10**18, (2076523404602, 7246200309, 435392763, 0, 0)),
)


def main():
    options = argparse.ArgumentParser(description=__doc__)
    options.add_argument('--controls-only', action='store_true', help='check the cofactor and the planted kernel')
    options.add_argument('--extended', action='store_true', help='verify all three disjoint intervals')
    options.add_argument('--portable', action='store_true', help='omit local CPU tuning when compiling')
    args = options.parse_args()

    trace = 13 * 29**739
    cofactor, remainder = divmod(trace**2 + 1, 610)
    require(remainder == 0 and math.gcd(cofactor, 610) == 1, 'incorrect factor at 610')
    require(cofactor % 24 == 17 and cofactor % 610 == 401, 'incorrect cofactor residues')
    require(all(cofactor % d for d in range(5, 1_000_037, 12)), 'unexpected small divisor congruent to 5 modulo 12')

    with tempfile.TemporaryDirectory() as directory:
        exe = Path(directory) / 'kernel-739'
        source = Path(__file__).with_name('benchmark_kernel_483.cpp')
        flags = ['-std=c++17', '-O3'] + ([] if args.portable else ['-march=native'])
        subprocess.run([os.environ.get('CXX', 'c++'), *flags, str(source), '-o', str(exe)], check=True)
        planted = 1009 * 1013**2
        expected = direct(planted, 1, 1100)
        require(expected[1] == [1009] and run(exe, planted, 1, 1100) == expected,
                'the planted kernel congruent to 1 modulo 8 failed')
        print('The exact cofactor residues and the planted kernel 1009 passed.', flush=True)
        if args.controls_only:
            return

        previous = 0
        intervals = INTERVALS if args.extended else INTERVALS[:1]
        for high, expected in intervals:
            counts, divisors = run(exe, cofactor, previous + 1, high)
            require(counts == expected and counts[-2:] == (0, 0) and not divisors,
                    'the cofactor certificate failed')
            print(f'Interval [{previous + 1}, {high}] has stage counts {counts}.', flush=True)
            previous = high

    # The kernel is 17 modulo 24, so use the next admissible integer above the limit.
    first_possible = previous + 1 + (16 - previous) % 24
    print(f'Every square removal from U²+1 leaves m at least {610 * first_possible}.')
    if args.extended:
        lower = math.isqrt(math.isqrt(29**(3*739)))+1
        ceiling = math.isqrt(cofactor // first_possible)
        require((len(str(lower)), len(str(ceiling))) == (811, 1072), 'incorrect prime endpoints')
        print('The size-qualified prime window has endpoints of 811 and 1072 digits.')


if __name__ == '__main__':
    main()
