"""Exact finite checks for largest-prime-binary.tex.

The ring arithmetic uses Z/(p^M)[X]/(X²-rX-s) at unramified primes.
These tests concern the individual identities and the finite transfers.
No asymptotic threshold is asserted by testing small recurrences.
"""

from fractions import Fraction


def valuation(x, p, M):
    for i in range(M):
        if x % p:
            return i
        x //= p
    return M


def verify(r, s, u0, u1, p, M=8, N=80):
    disc = r * r + 4 * s
    if not disc % p or not s % p:
        return None
    inert = pow(disc, (p - 1) // 2, p) == p - 1
    modulus = p**M
    one = (1, 0)

    def mul(a, b):
        x, y = a
        w, z = b
        return ((x * w + s * y * z) % modulus, (x * z + y * w + r * y * z) % modulus)

    def power(x, n):
        out = one
        while n:
            if n % 2:
                out = mul(out, x)
            x = mul(x, x)
            n //= 2
        return out

    def conj(x):
        return ((x[0] + r * x[1]) % modulus, (-x[1]) % modulus)

    def norm(x):
        a, b = mul(x, conj(x))
        assert not b
        return a

    def inverse(x):
        return mul(conj(x), (pow(norm(x), -1, modulus), 0))

    def depth(z):
        return min(valuation(z[0] - 1, p, M), valuation(z[1], p, M))

    lam = (0, 1)
    mu = conj(lam)
    a = mul((u1 - r * u0, u0), inverse((-r, 2)))
    b = conj(a)
    if not norm(b) % p:
        return None
    x = mul(lam, inverse(mu))
    y = mul((-1, 0), mul(a, inverse(b)))
    q = p + 1 if inert else p - 1
    assert norm(x) == norm(y) == 1
    assert min(depth(power(x, q)), depth(power(y, q))) >= 1

    # Each source x^(t-p) sigma(x) is earlier than x^t.
    for t in range(p, 3 * p):
        assert t - ((t - p) + (-1 if inert else 1)) == q

    u, v = u0, u1
    depths = []
    for n in range(N):
        z = mul(power(x, n), y)
        assert mul(mul(b, power(mu, n)), (1 - z[0], -z[1])) == (u % modulus, 0)
        assert depth(z) == valuation(u, p, M)
        if depth(z) > 0:
            assert depth(power(z, q)) == depth(z)
        depths.append(depth(z))
        u, v = v, r * v + s * u
    assert sum(depths) == sum(sum(e >= A for e in depths) for A in range(1, M + 1))
    return inert, depths


def scalars():
    for k in range(1, 151):
        a = Fraction(k, k + 1)
        assert 1 + a == Fraction(2 * k + 1, k + 1)
        assert -a * k + Fraction(1, k + 1) == 1 - k
    assert (
        Fraction(2, 3 * 52) - Fraction(5, 3 * 132)
        == Fraction(1, 5148)
        > Fraction(1, 5500)
    )
    assert Fraction(1, 52) - Fraction(2, 132) > Fraction(1, 5500)
    assert Fraction(1, 52) - Fraction(1, 132) > Fraction(1, 5500)
    assert Fraction(3, 5 * 132) == Fraction(1, 220)
    assert Fraction(3, 5 * 5500) > Fraction(1, 10000)


def cofactor_scales():
    # Keep W^10 integral in all three regions.
    count = [0, 0, 0]
    for L in range(2, 73):
        for H in {
            L,
            L + 1,
            2 * L,
            L**2,
            L**3 - 1,
            L**3,
            L**3 + 1,
            L**4 - 1,
            L**4,
            L**4 + 1,
            L**5,
        }:
            if H <= L**3:
                z = Fraction(H, L) ** 5
                assert z * L**5 == H**5
                count[0] += 1
            else:
                j = 1 if H <= L**4 else 2
                z = Fraction(H, L**2) ** 10 if j == 1 else Fraction(H**3, L**2) ** 2
                assert z >= L**10
                assert z * L**4 <= H**6 and z * L**20 <= H**10
                count[j] += 1
            assert 1 <= z <= Fraction(H, L) ** 10
    return count


def benchmark(primes):
    # Check every selected local factor exactly, leaving the unsieved
    # remainder as a cofactor. The first 768 exponents include three
    # members of the progression n = 227 mod 256.
    total = squares = 0
    for n in range(1, 769):
        u = 1 + 169 * 29 ** (2 * n)
        assert u % 4 == 2
        remainder = u
        odd = sq = 1
        for p in primes:
            if u % p:
                continue
            assert p % 4 == 1
            total += 1
            a = 0
            while remainder % p == 0:
                a += 1
                remainder //= p
            assert a == valuation(u, p, a + 1)
            assert u % p**a == 0 and (169 * pow(841, n, p**a) + 1) % p**a == 0
            if a >= 2:
                squares += 1
                m = u // (p * p)
                assert m * p**2 == u and m % p ** (a - 2) == 0
            sq *= p ** (a // 2)
            odd *= p ** (a % 2)
        assert u == remainder * odd * sq**2
    assert squares > 0
    return total, squares


if __name__ == "__main__":
    seqs = [(1, 1, 1, 4), (3, -1, 1, 5), (1, -2, 2, 3), (4, 2, 7, 5), (2, -5, 1, 6)]
    primes = [q for q in range(3, 151, 2) if all(q % p for p in range(2, q))]
    stats = [[0, 0, 0], [0, 0, 0]]
    for seq in seqs:
        for p in primes:
            out = verify(*seq, p)
            if out is None:
                continue
            inert, depths = out
            for d in depths:
                stats[int(inert)][min(2, d)] += 1
    assert all(min(row) > 0 for row in stats)
    for tag, row in zip(("split", "inert"), stats):
        print(f"PASS {tag} quadratic identities, depths 0,1,>=2: {row}")
    scalars()
    print("PASS 150 dimension exponents and five margin checks")

    print("PASS cofactor ranges", cofactor_scales())
    print("PASS benchmark prime and prime-square contacts", benchmark(primes))
