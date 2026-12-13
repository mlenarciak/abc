"""Exact CRT and exponent-vector tests. No floating point or unproved primality."""
from math import gcd, prod
from random import Random

from benchmark_log_lattice import grid


def verify(primes, exponents, aux, sign):
    assert len(primes) == len(exponents) and len(set(aux)) == len(aux)
    assert all(ell > 2 and ell % 2 and all(ell % j for j in range(2, ell))
               for ell in aux)
    h, phi = prod(aux), prod(ell-1 for ell in aux)
    assert sign in (-1, 1) and gcd(h, phi) == gcd(h, prod(primes)) == 1
    residues = [n % h for n in exponents]
    a0 = prod(p**m for p, m in zip(primes, residues))
    t = pow(-pow(a0, -1, h), pow(h, -1, phi), h)
    d = 1 + a0 * t**h
    assert 0 < t <= h and d % h == 0
    # Compare exponents in X=A*x^d and (d-1)/A=B^h.
    # This avoids writing a denominator-dependent integer of size p^d.
    for n, u in zip(exponents, residues):
        q, a = divmod(n, d)
        assert n == a + q*d
        b, rem = divmod(u-a, h)
        assert rem == 0 and u == a + b*h
    assert sign**h == sign
    return d


def main():
    rng = Random(74935)
    trials = bits = 0
    for aux in [(3,), (5, 7), (11, 17, 19)]:
        for i in range(12):
            for sign in (-1, 1):
                d = verify((13, 29), (2, 2*i), aux, sign)
                bits = max(bits, d.bit_length())
                d = verify((2, 13, 29, 37), [rng.randint(-10**6, 10**6)
                                          for _ in range(4)], aux, sign)
                trials += 2
                bits = max(bits, d.bit_length())
    for i in range(15):
        assert verify((13, 29), (2, 2*i), (5,), 1) % 5 == 0
    print("PASS", trials + 15, "parameter sets, largest degree uses", bits, "bits")
    for k, r, q in [(1, 4, 3), (2, 2, 2), (2, 2, 5), (1, 4, 2)]:
        print((k, r, q), "binary grid size, polynomial and joint ranks:",
              grid(k, r, q, binary=True))


if __name__ == "__main__":
    main()
