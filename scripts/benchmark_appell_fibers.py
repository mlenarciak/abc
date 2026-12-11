"""Exhaust positive integral fibers of the alternating-power Pell words."""

from math import isqrt
from pathlib import Path
import subprocess
import tempfile

import numpy as np


def trace(k, a, r, modulus=None):
    """Use digit matrices over Z or a NumPy grid of residues."""
    f = 1 + a * r
    if modulus:
        f %= modulus
    powers = [1]
    for _ in range(k):
        value = powers[-1] * f
        powers.append(value % modulus if modulus else value)
    x, y, z, w = 1, 0, 0, 1
    for i in range(k):
        exponent = i // 2 if i % 2 == 0 else k - (i + 1) // 2
        digit = a * powers[exponent]
        u, v = x * digit + y, z * digit + w
        if modulus:
            u, v = u % modulus, v % modulus
        x, y, z, w = u, x, v, z
    value = (a * powers[k] + r) * (x*x + y*y) + 2 * (x*z + y*w)
    return value % modulus if modulus else value


def iroot(n, degree):
    lo, hi = 0, 1 << (1 + n.bit_length() // degree)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**degree <= n:
            lo = mid
        else:
            hi = mid
    assert lo**degree <= n < (lo + 1)**degree
    return lo


def projections(k, target, limit):
    masks = [[], []]
    for q in range(3, limit + 1, 2):
        if any(q % z == 0 for z in range(3, isqrt(q) + 1, 2)):
            continue
        residues = np.arange(q, dtype=np.int64)
        grid = trace(k, residues[:, None], residues[None, :], q)
        # Check coordinates and reduction against a separately evaluated integer row.
        assert grid[2 % q, 6 % q] == trace(k, 2, 6) % q
        matches = grid == target % q
        for i, axis in enumerate((1, 0)):
            mask = matches.any(axis=axis)
            masks[i].append((q, mask))
    return masks


def projected_integers(executable, bound, tests):
    # The first tests are packed into periodic machine words by the C helper.
    ranked = sorted(tests, key=lambda test: (int(test[1].sum()) / test[0], test[0]))
    early = [t for t in ranked if t[0] <= 109][:17]
    first_primes = {q for q, _ in early}
    ordered = sorted(early, key=lambda t: t[0]) + [t for t in ranked if t[0] not in first_primes]
    lines = [f'{bound} {len(ordered)}']
    for q, mask in ordered:
        lines.append(f'{q} ' + ''.join('1' if allowed else '0' for allowed in mask))
    result = subprocess.run([executable], input='\n'.join(lines) + '\n', text=True,
                            capture_output=True, check=True)
    return [int(value) for value in result.stdout.split()]


def exact_coordinate(k, target, fixed, axis):
    # The matrix entries and the trace increase with either positive coordinate.
    a_degree, r_degree = (k + 1)**2, k*k
    fixed_degree, free_degree = (a_degree, r_degree) if axis == 0 else (r_degree, a_degree)
    upper = iroot(target // fixed**fixed_degree, free_degree)
    lo, hi = 1, upper // 2 + 1
    while lo < hi:
        mid = (lo + hi) // 2
        a, r = (fixed, 2*mid) if axis == 0 else (2*mid, fixed)
        value = trace(k, a, r)
        if value == target:
            return a, r
        if value < target:
            lo = mid + 1
        else:
            hi = mid
    return None


def check_fibers(executable, b, first):
    target = 26 * 29**b
    k = first
    while 2**(2*k + 1) * 5**(k*k) <= target:
        bound = iroot(target, (k + 1)**2 + k*k)
        if bound > 1000:
            tests = projections(k, target, 251 if bound > 10**9 else 109)
            candidates = [projected_integers(executable, bound, side) for side in tests]
        else:
            candidates = [range(2, bound + 1, 2)] * 2
        for axis, values in enumerate(candidates):
            for fixed in values:
                point = exact_coordinate(k, target, fixed, axis)
                if point is not None:
                    raise AssertionError((k, b, point))
        if k == first or bound > 10**9:
            print(f'b={b}, k={k}: cutoff {bound:,}, final candidates '
                  f'{len(candidates[0])}/{len(candidates[1])}, exact points 0.', flush=True)
        k += 1
    print(f'b={b}: checked lengths k={first} through {k-1}; '
          f'the increasing height lower bound excludes every k >= {k}.', flush=True)


def main():
    source = Path(__file__).with_name('benchmark_packed_projection.c')
    with tempfile.TemporaryDirectory() as work:
        executable = Path(work) / 'projection'
        subprocess.run(['cc', '-std=c17', '-O3', '-Wall', '-Wextra', '-Werror',
                        str(source), '-o', str(executable)], check=True)
        # Directly compare the bit-packed sieve with integer-by-integer checking,
        # including a nonempty projection, a partial last word, and both endpoints.
        target = trace(5, 6, 12)
        for axis, side in enumerate(projections(5, target, 109)):
            for terms, bound in ((7, 3197), (len(side), 3198)):
                selected = side[:terms]
                expected = [n for n in range(2, bound + 1, 2) if all(mask[n % q] for q, mask in selected)]
                assert projected_integers(executable, bound, selected) == expected
                assert (6, 12)[axis] in expected
            assert exact_coordinate(5, target, (6, 12)[axis], axis) == (6, 12)
        for b, first in ((227, 5), (483, 5), (739, 6)):
            check_fibers(executable, b, first)


if __name__ == '__main__':
    main()
