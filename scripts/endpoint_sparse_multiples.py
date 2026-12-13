"""Reproduce the affine block and benchmark comparisons in Note 89."""
from itertools import product
from math import comb, gcd

from endpoint_quartic_gcd import rows


def block_checks():
    # Complete affine blocks in one pair and one unit coordinate.
    for L in range(1, 21):
        weights = [(d, j, e) for d in range(L+1) for j in range(d+1)
                   for e in range(L+1)]
        assert len(weights) == comb(L+2, 2)*(L+1)
        assert sum(d-2*j for d, j, e in weights) == 0
        # The unit powers contribute a single zero-sum vector.
        for mu in ((1, -1, 0), (3, 5, -8), (0, 0, 0)):
            assert sum(sum(v*e for v in mu) for d, j, e in weights) == 0

    # For F=X^4+Y^4, G=169*T²+1, the leading monomial ideal is
    # (X^4,T²)^l. Count the complement in the affine degree box
    # both directly and by the adjacent relations.
    def dim(a, b):
        return comb(a+2, 2)*(b+1) if min(a, b) >= 0 else 0
    count = 0
    for L in range(4, 33):
        for l in range(1, L//4+1):
            n = dim(L, L)
            lost = sum(L+1-i for i, j in product(range(L+1), repeat=2)
                       if i//4+j//2 < l)
            rank = sum(dim(L-4*t, L-2*(l-t)) for t in range(l+1))
            relations = sum(dim(L-4*(t+1), L-2*(l-t)) for t in range(l))
            assert n-lost == rank-relations
            assert lost <= 4*l*(l+1)*(L+1)
            count += 1
    print(f"Affine weight boxes: 20. Ideal dimension checks: {count}.")


def benchmark_comparison():
    pairs, _ = rows()
    tested = 0
    peak = 0
    shifted_peak = 0
    for a, b in pairs:
        H = max(a, b)
        F = a**4+b**4
        assert F <= 2*H**4 and F % 11
        x = 1
        while x**3 <= 16*H**16:
            g = gcd(F, 169*x*x+1)
            peak = max(peak, g)
            shifted_peak = max(shifted_peak, gcd(F, a-x), gcd(F, b-x))
            # If a prime of the benchmark size were shared then its
            # square would divide gcd(F^2, 169*x²+1).
            g2 = gcd(F*F, 169*x*x+1)
            if g2*g2 >= x**3:
                assert x**3 <= F**4 <= 16*H**16
            tested += 1
            x *= 29
    assert (len(pairs), tested, peak, shifted_peak) == (60, 2190, 818, 5218)
    print(f"Actual endpoint rows: {len(pairs)}. Index pairs: {tested}.")
    print(f"Maximum gcd with the benchmark expression: {peak}. "
          f"Maximum gcd with a shifted coordinate: {shifted_peak}.")


if __name__ == "__main__":
    block_checks()
    benchmark_comparison()
