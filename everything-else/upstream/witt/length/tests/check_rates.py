"""Exact rational checks for both error budgets and the floor estimate."""

from fractions import Fraction as Q


def log_lower(n):
    z = Q(n - 1, n + 1)
    return sum(2 * z ** j / j for j in range(1, 20, 2))


log2 = log_lower(2)
log3 = log_lower(3)
assert log2 > Q("0.693147") and log3 > Q("1.098612")
assert 2 * log2 + log3 > Q("2.4849")
assert 4 * log2 + 1 - Q(16, 14) > Q("2.6")
assert Q(3, 26) + Q(1, 18) == Q(20, 117)

# v and u are measured in units of epsilon. At most one extra step
# is needed to justify the starting index in the large-p first row.
rows = [
    ("target large", Q(2), Q(8), Q(0), Q(40), 7, Q(45, 7), Q(1), "2.391"),
    ("target all", Q(2), Q(8), Q(40, 117), Q(4760, 117), 5, Q(9), Q(1, 2), "2.517"),
    ("count large", Q(1, 2), Q(4), Q(0), Q(14), 10, Q(63, 10), Q(5, 3), "2.305"),
    ("count all", Q(1, 2), Q(4), Q(10, 117), Q(1658, 117), 7, Q(9), Q(1), "2.386"),
]
for name, v, u, tax, c, i, a, g, bound in rows:
    assert tax == (0 if "large" in name else v * Q(20, 117))
    assert 12 * v + 2 * u + 2 * tax == c
    first = 5 if "target" in name else 10
    assert 9 * first * v < 100
    if "large" in name:
        assert i * (6 + Q(6, 2 * first)) * v < 100
        assert a == 6 + Q(6, 2 * i)
    else:
        assert i <= first and a == 9
    x = (2 * i - 3) / g
    floor = Q("2.6") if x == 14 else Q("3.4849") - 12 / x
    lhs = 1 + (i*i*a - 9) * v / ((2*i-3) * c)
    assert lhs < Q(bound) < floor
    print(name, "coefficient", c, "factor", g, "margin", floor - lhs)

# Vary the length near powers of p^3. At p=3 one hits both limiting
# coefficient inequalities in the limit along r=27^b.
count = 0
for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 97, 101):
    base = p**3
    for exponent in range(1, 21):
        for offset in range(-9, 10):
            r = base**exponent + offset
            assert r > 0
            W = sum(r // base**i for i in range(exponent + 1))
            assert r <= W and (base - 1) * W <= r * base
            assert W * 26 <= 27 * r and (r // base) * 18 * p <= r * (p - 1)
            assert (W == r) == (r < base)
            for name, v, u, tax, c, *_ in rows:
                if "large" in name and r >= base:
                    continue
                floor_rate = 2*u + 6*v + Q(6*W, r)*v + Q(2*p*(r // base), (p-1)*r)*v
                assert floor_rate <= c
                if r < base:
                    assert floor_rate == 12*v + 2*u
                count += 1
print("PASS", len(rows), "logarithmic comparisons and", count, "floor rates")
