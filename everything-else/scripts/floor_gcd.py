"""Exact controls for Note 149. Numerical gcd samples are not a proof of a limit."""

from itertools import product
from math import gcd, prod


def check_strips():
    # Allow different degree vectors. Count the two boundary events directly.
    count = 0
    for side in range(1, 5):
        widths = [(i, j) for i in range(side + 1) for j in range(side + 1 - i)]
        for dimension in (1, 2, 3):
            points = list(product(range(side), repeat=dimension))
            for pairs in product(widths, repeat=dimension):
                r, s = zip(*pairs, strict=True)
                mixed = (
                    side**dimension
                    - prod(side - i for i in r)
                    - prod(side - j for j in s)
                    + prod(side - i - j for i, j in pairs)
                )
                actual = sum(
                    any(x[i] < r[i] for i in range(dimension))
                    and any(x[i] >= side - s[i] for i in range(dimension))
                    for x in points
                )
                assert actual == mixed
                off_diagonal = sum(
                    r[i] * s[j]
                    for i in range(dimension)
                    for j in range(dimension)
                    if i != j
                )
                assert mixed * side**2 <= off_diagonal * side**dimension
                count += 1
    return count


def multiply(x, y):
    # Z[T]/(T²-T+1). The basis is 1,T.
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c + b * d


def power(x, n):
    assert n >= 0
    y = (1, 0)
    for _ in range(n):
        y = multiply(y, x)
    return y


def t_power(n):
    # T has order six, including for negative exponents.
    return power((0, 1), n % 6)


def check_translated_ideal():
    # f=X-T and g=X²-T+1 in Q[T,T^-1,X] give X=T and T²-T+1=0.
    # This quotient has dimension two. Find the last independent columns,
    # whose complement is the pivot set of a kernel in descending order.
    assert multiply((0, 1), (0, 1)) == (-1, 1)
    assert power((0, 1), 6) == (1, 0)
    tested = 0
    for size in range(1, 25):
        box = [
            (e, j)
            for j in range(size + 1)
            for e in range(-3 * size + 2 * j, 3 * size - 2 * j + 1)
        ]
        assert len(box) == (size + 1) * (4 * size + 1)
        for k, b in ((0, 0), (-2, 1), (-1, -1), (1, 1), (2, 2)):
            a, c = t_power(k)
            # The translated variable X - b*T^k has this image.
            shift = (-b * a, 1 - b * c)
            powers = [power(shift, j) for j in range(size + 1)]
            for slope in (-2, 1):
                saved = []
                for e, j in sorted(box, key=lambda m: (slope * m[0], m)):
                    v = multiply(t_power(e), powers[j])
                    if v == (0, 0):
                        continue
                    if saved:
                        (x, y), _ = saved[0]
                        if x * v[1] == y * v[0]:
                            continue
                    saved.append((v, slope * e))
                    if len(saved) == 2:
                        break
                assert len(saved) == 2
                assert abs(sum(weight for _, weight in saved)) <= 6 * size * abs(slope)
                tested += 1
    return tested


def strip_part(z, primes):
    assert z > 0
    for p in primes:
        while z % p == 0:
            z //= p
    return z


def integer_parts():
    best = [0, 0]
    for n in range(1, 601):
        x = 3**n // 2**n
        y = 9**n // 4**n
        f = 1 + 169 * 29 ** (2 * n)
        for i, (a, b) in enumerate(((x, y), (x * x + y * y + 1, f))):
            g = gcd(a, b)
            best[i] = max(best[i], g)
            # Outside-S denominator after reducing a/b.
            for s in ((), (2, 3), (2, 3, 13, 29)):
                outside = strip_part(b, s)
                assert outside == strip_part(b // g, s) * strip_part(g, s)
                assert strip_part(g, s) == gcd(strip_part(a, s), outside)
    return best


if __name__ == "__main__":
    n_strips = check_strips()
    n_ideal = check_translated_ideal()
    samples = integer_parts()
    print(f"Checked {n_strips} mixed boundaries and {n_ideal} translated ideals.")
    print(f"Maximum sample gcds through n=600, in the order of the paper: {samples}")
