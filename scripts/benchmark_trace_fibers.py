"""Test both small coordinates for the period-nine trace on the whole progression."""

import numpy as np


# The first twenty primes in each list leave only a few thousand candidates.
A_PRIMES = (
    31, 71, 37, 67, 179, 127, 271, 311, 61, 149, 229, 151, 73, 227, 89, 139,
    211, 331, 109, 241, 173, 239, 307, 283, 233, 347, 97, 349, 41, 23, 113, 79,
)
R_PRIMES = (
    53, 67, 7, 151, 197, 41, 61, 113, 241, 37, 97, 229, 179, 71, 239, 181,
    23, 311, 83, 307, 89, 109, 293, 337, 73, 79, 167, 3, 269, 59, 227,
)
PERIOD = 105
SMALL_MODULI = (
    3, 5, 7, 11, 13, 17, 29, 31, 37, 41, 43, 61, 67, 71, 97, 113, 181, 193,
    211, 241, 257, 271, 281, 313, 337, 401, 421, 449, 541, 577, 641, 673,
    769, 1061, 2017,
)
LARGE_MODULI = (
    2161, 2521, 2689, 3361, 4481, 6637, 7681, 7937, 9001, 9601, 10753, 12097,
    13441, 14071, 15121, 17921, 22111, 26209, 26881, 57601, 68993,
)


def trace_values(a, r, p):
    f = (1 + a*r) % p
    f2 = f*f % p
    x, y, z, w = 1, 0, 0, 1
    for digit in (a, a*f2*f % p, a*f % p, a*f2 % p):
        x, y, z, w = (x*digit+y) % p, x, (z*digit+w) % p, z
    denom = (x*x+y*y) % p
    off_diag = (x*z+y*w) % p
    return (((a*(f2*f2 % p)+r) % p)*denom+2*off_diag) % p


def trace_grid(p):
    residues = np.arange(p, dtype=np.int64)
    return trace_values(residues[:, None], residues[None, :], p)


def survivor_counts(primes, masks, bound):
    counts = [0] * len(primes)
    for start in range(1, bound//2+1, 500_000):
        stop = min(start+500_000, bound//2+1)
        candidates = 2*np.arange(start, stop, dtype=np.int64)
        for i, p in enumerate(primes):
            candidates = candidates[masks[p][candidates % p]]
            counts[i] += len(candidates)
            if not len(candidates):
                break
    return counts


def progression_survivors(bound):
    common = [[], []]
    varying = [[[] for _ in range(PERIOD)] for _ in range(2)]
    for p in SMALL_MODULI + LARGE_MODULI:
        assert p == 29 or pow(29, 256*PERIOD, p) == 1
    for p in SMALL_MODULI:
        grid = trace_grid(p)
        targets = [26*pow(29, 227+256*j, p) % p for j in range(PERIOD)]
        for value in set(targets):
            hits = grid == value
            for axis, mask in enumerate((hits.any(axis=1), hits.any(axis=0))):
                if all(t == value for t in targets):
                    common[axis].append((p, mask))
                else:
                    for j, t in enumerate(targets):
                        if t == value:
                            varying[axis][j].append((p, mask))

    def apply_masks(values, masks):
        for p, mask in masks:
            values = values[mask[values % p]]
            if not len(values):
                break
        return values

    for axis, label in enumerate(("A", "R")):
        for masks in [common[axis], *varying[axis]]:
            masks.sort(key=lambda item: int(np.count_nonzero(item[1])) / item[0])
        survivors = []
        for start in range(1, bound//2+1, 1_000_000):
            stop = min(start+1_000_000, bound//2+1)
            shared = apply_masks(2*np.arange(start, stop, dtype=np.int64), common[axis])
            for j, masks in enumerate(varying[axis]):
                survivors.extend((j, int(n)) for n in apply_masks(shared, masks))
        after_small = len(survivors)
        assert after_small == (3447, 2043)[axis]
        for p in LARGE_MODULI:
            residues = np.arange(p, dtype=np.int64)
            remaining = []
            for j, n in survivors:
                target = 26*pow(29, 227+256*j, p) % p
                a, r = (n % p, residues) if axis == 0 else (residues, n % p)
                if np.any(trace_values(a, r, p) == target):
                    remaining.append((j, n))
            survivors = remaining
            if not survivors:
                break
        assert not survivors and p == (68993, 22111)[axis]
        print(f"All {PERIOD} index classes, {label}: {after_small} candidate pairs after "
              f"{len(SMALL_MODULI)} moduli, zero after modulus {p}.")


def main():
    target = 26*29**227
    bound = 135_270_438
    assert bound**41 <= target < (bound+1)**41
    a_masks, r_masks = {}, {}
    for p in sorted(set(A_PRIMES) | set(R_PRIMES)):
        traces = trace_grid(p)
        # A known integral row checks orientation and both projections.
        control = 2*3277156461813754448117726727425762601
        assert traces[6 % p, 12 % p] == control % p
        hits = traces == target % p
        a_masks[p] = hits.any(axis=1)
        r_masks[p] = hits.any(axis=0)

    a_counts = survivor_counts(A_PRIMES, a_masks, bound)
    r_counts = survivor_counts(R_PRIMES, r_masks, bound)
    assert a_counts[19:] == [2632, 1607, 976, 597, 365, 219, 130, 68, 38, 20, 9, 2, 0]
    assert r_counts[19:] == [2057, 1237, 744, 443, 259, 152, 85, 44, 22, 8, 3, 0]
    print(f"b=227, all {bound//2:,} positive even values through {bound:,} in each projection.")
    print(f"A survivors after 20 and {len(A_PRIMES)} primes: {a_counts[19]}, {a_counts[-1]}.")
    print(f"R survivors after 20 and {len(R_PRIMES)} primes: {r_counts[19]}, {r_counts[-1]}.")
    progression_survivors(bound)


if __name__ == "__main__":
    main()
