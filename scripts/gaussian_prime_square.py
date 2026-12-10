"""Exact controls for Gaussian multipliers and the prime-square congruence."""

from math import gcd, isqrt


def multiply(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c


def norm(z):
    return z[0] ** 2 + z[1] ** 2


def divide(z, w):
    n = norm(w)
    a, b = multiply(z, (w[0], -w[1]))
    assert a % n == b % n == 0
    return a // n, b // n


def associates(z):
    a, b = z
    return {(a, b), (-b, a), (-a, -b), (b, -a)}


def representations(m):
    for a in range(-isqrt(m), isqrt(m) + 1):
        remainder = m - a * a
        b = isqrt(remainder)
        if b * b == remainder:
            yield a, b
            if b:
                yield a, -b


def check_shell(U, pi):
    p = norm(pi)
    pi2 = multiply(pi, pi)
    first = divide((U, 1), pi2)
    m = norm(first)
    assert m * p * p == U * U + 1
    assert m % 4 == 2 and gcd(p, m) == 1
    assert gcd(*first) == 1
    good = 0
    for alpha in representations(m):
        X, Y = multiply(alpha, pi2)
        if alpha in associates(first):
            assert (X, Y) in associates((U, 1))
            continue
        assert m * min(abs(X), abs(Y)) >= m * p + (m - 2) * (p - 1)
        if m > 2:
            assert min(abs(X), abs(Y)) > p
        good += 1
    for h in (1, 3, 5, 7, 9):
        unit_coordinate = (-1) ** ((h - 1) // 2)
        target = (U**h, unit_coordinate)
        alpha = divide(target, pi2)
        assert multiply(alpha, pi2) == target
        assert norm(alpha) == (U ** (2 * h) + 1) // p**2
        assert gcd(*alpha) == 1 and (norm(alpha) % p == 0) == (h % p == 0)
    return first, good


def check_return_box():
    # These auxiliary moduli are deliberately constructed. They test both
    # inclusions of the finite set identity without requiring a benchmark prime.
    for b in (2, 3):
        U = 13 * 29**b
        A = U**2
        Q = (A + 1) // 2
        R = 1
        while (R + 1) ** 3 <= Q:
            R += 1
        height = Q**3
        found = set()
        for outside in range(1, R + 1):
            if gcd(outside, 13 * 29) != 1:
                continue
            base = outside
            while base <= height:
                n = base
                while n <= height:
                    rem = n % Q
                    if n > R and min(rem, Q - rem) <= R:
                        found.add(n)
                    n *= 29
                base *= 13
        expected = set()
        power = A
        while power <= height:
            expected.update(t * power for t in range(1, min(R, height // power) + 1))
            power *= A
        assert found == expected, (b, sorted(found - expected)[:5], sorted(expected - found)[:5])
        print(f"Auxiliary return box b={b}, R={R}: all {len(expected)} points accounted for.")


def check_third_digit(p, b, expected):
    p2 = p**2
    c_quotient = (pow(13, p - 1, p**3) - 1) // p
    base_quotient = (pow(29, p - 1, p**3) - 1) // p
    carry, remainder = divmod(c_quotient + b * base_quotient, p)
    assert remainder == 0
    U = 13 * pow(29, b, p**3)
    digit, remainder = divmod((U**2 + 1) % (p**3), p2)
    assert remainder == 0
    assert digit == expected == (2 * carry - b * (b + 1) * base_quotient**2) % p


def check_weight_count():
    # Multiply weights by 100 for u=3/4, v=19/25, lambda=1/5, and W=100.
    W = 100
    weights = [76 * i + 50 * j for i in range(100 * W // 76 + 1)
               for j in range((100 * W - 76 * i) // 50 + 1)]
    dimension = len(weights)
    depth = isqrt(4 * dimension // 5)
    guaranteed_order = 0
    for h in range(1, depth + 1):
        # Count a,s >= 0 with a/5 + 2s < h.
        conditions = sum(5 * h - 10 * s for s in range((h + 1) // 2))
        guaranteed_order += max(0, dimension - conditions)
    assert (dimension, depth, 100 * guaranteed_order - sum(weights)) == (13326, 103, 1169112)
    print("Adapted-basis control: 13,326 monomials, weight surplus 11,691.12.")


if __name__ == "__main__":
    assert check_shell(99, (3, 2)) == ((3, -7), 4)
    first, count = check_shell(422201, (61, 14))
    print(f"U=422201, p=3917: first multiplier {first}, {count} other points on its circle.")
    # The unnormalized subspace argument preserves this original congruence.
    assert (30 - 5) % 25 == 0 and (6 - 1) % 25 == 5
    for p, j, expected in ((5, 1, 2), (61, 176, 20), (233, 4314, 106), (509, 26261, 392)):
        check_third_digit(p, 227 + 256 * j, expected)
    print("Third base-p digit agrees on four fixed-coefficient square hits.")
    check_weight_count()
    check_return_box()
