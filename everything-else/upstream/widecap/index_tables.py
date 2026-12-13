"""Reproduce the index comparisons without constructing the towers.

All bounds use rational arithmetic. The only analytic input to the
arithmetic is the geometric bound on the tail of 2 atanh(z).
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil


def atanh_sum(x):
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    n = 26
    acc = sum(2 * z ** (2*i+1) / (2*i+1) for i in range(n))
    tail = 2 * z ** (2*n+1) / ((2*n+1) * (1-z*z))
    return acc, acc + tail


LOG2, LOG2_UP = atanh_sum(Q(2))
assert Q("0.6931471803") < LOG2 < LOG2_UP < Q("0.6931471808")


@lru_cache(maxsize=None)
def log_bounds(x):
    x = Q(x)
    assert x > 0
    if x < 1:
        lo, hi = log_bounds(1/x)
        return -hi, -lo
    b = x.numerator.bit_length() - x.denominator.bit_length()
    if x < 2**b:
        b -= 1
    lo, hi = atanh_sum(x / (2**b))
    return b * LOG2 + lo, b * LOG2_UP + hi


def low(x):
    return log_bounds(Q(x))[0]


def high(x):
    return log_bounds(Q(x))[1]


@dataclass(frozen=True)
class Schedule:
    label: str
    power: int
    exponent: int
    width: Q
    gap: Q
    bottom: Q
    top: Q
    charge: Q
    floor: int
    slope: Q
    logarithm: Q
    constant: Q
    binary: Q
    affine: Q
    intercept: Q
    test: Q
    sharp: tuple[int, int, int]
    examples: tuple[int, ...]

    def continuous(self, d):
        a = self.slope*d + self.constant
        lo = max(self.floor, ceil(a + self.logarithm*low(d)))
        hi = max(self.floor, ceil(a + self.logarithm*high(d)))
        assert lo == hi
        return lo

    def search(self, d):
        d = Q(d)
        k = (ceil(d)-1).bit_length()
        assert 2 ** (k-1) < d <= 2**k
        line = min(self.affine*d + self.intercept,
                   self.slope*d + self.binary*k + self.constant)
        return max(self.floor, ceil(line))

    def compare_cost(self, d):
        assert d >= 8
        m = self.continuous(d)
        t = max(Q("23.026"), Q("2.56")*d - self.gap)
        w = self.width*d*d
        assert w >= 100
        assert t >= 10*high(10)
        # log s is between t and t+10^-4 at s = ceil(exp(t)).
        v = t + Q("0.0001")
        lo = self.power*t + self.exponent*low(w) + low(t*self.bottom/3)
        hi = self.power*v + self.exponent*high(w) + high(v*self.top/Q("2.05"))
        assert lo > 50*(m-1)*LOG2_UP, (self.label, d, "lower comparison")
        assert hi < 50*m*LOG2, (self.label, d, "upper comparison")
        assert self.power*t + self.exponent*high(w) + high(v) + self.charge < 50*m*LOG2
        return m

    def audit(self):
        scale = 50*LOG2
        assert self.power*Q("2.56") <= self.slope*scale
        assert 2*self.exponent + 1 <= self.logarithm*scale
        assert self.binary > self.logarithm*LOG2_UP
        assert (self.exponent*high(self.width) + high("2.56") + self.charge
                - self.power*self.gap < self.constant*scale)
        assert high(self.top / Q("2.05")) + self.power*Q("0.0001") < self.charge
        assert self.search(Q("2.00001")) == self.floor
        assert self.search(Q("1.00001")) == self.floor
        assert self.continuous(self.test) == self.floor + 1 == self.search(self.test)
        a, b, c = self.sharp
        for f, m, d in ((a, self.floor, Q("2.00001")),
                        (b, self.floor+1, self.test),
                        (c, self.floor+1, self.test+1)):
            assert f*m < ceil(64000*d) <= (f+1)*m
        for d, j in zip((11, 16, 64, 101, 128, 1001), self.examples, strict=True):
            assert self.search(d) == j
            assert self.continuous(d) <= self.continuous(d + Q("0.000001")) <= j


SCHEDULES = [
    Schedule("Jet", 42, 6, Q(1200), Q("1.36"), Q("3.6e40"), Q("3.625e40"),
             Q("93.01"), 33, Q("3.102372"), Q("0.375101"), Q("2.29015"),
             Q("0.260001"), Q("3.2"), Q("2.2"), Q("9.6251"),
             (3878, 18117, 20000), (38, 53, 203, 318, 402, 3111)),
    Schedule("Cap", 23, 4, Q(1200), Q("1.36"), Q("8e28"), Q("8.5e28"),
             Q("66.10"), 19, Q("1.698918"), Q("0.259686"), Q("1.85013"),
             Q("0.180002"), Q("1.73"), Q("2.138555"), Q("9.74656"),
             (6736, 31188, 34388), (22, 30, 112, 175, 221, 1705)),
    Schedule("Patch", 19, 4, Q(768), Q("1.299"), Q("21e30"), Q("22e30"),
             Q("71.50"), 17, Q("1.403454"), Q("0.259686"), Q("2.14484"),
             Q("0.180002"), Q("1.429102"), Q("2.486331"), Q("10.15585"),
             (7529, 36109, 39665), (19, 26, 94, 146, 184, 1409)),
    Schedule("WideCap", 19, 4, Q(20, 3), Q("1.299"), Q("21e30"), Q("22e30"),
             Q("71.50"), 16, Q("1.403454"), Q("0.259686"), Q("1.597"),
             Q("0.180002"), Q("1.429423"), Q("1.93527"), Q("9.83952"),
             (8000, 37042, 40807), (18, 25, 93, 145, 183, 1409)),
]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run the checks without -O.")
    fixed = [(11, 16, 64, 128), (11, 16, 64, 128),
             (10, 11, 16, 64, 101, 128), (8, 10, 11, 16, 64, 101, 128)]
    for row, points in zip(SCHEDULES, fixed, strict=True):
        row.audit()
        print(row.label)
        print("  Search indices for d = 11, 16, 64, 101, 128, 1001")
        print(" ", *row.examples)
        print("  Cost between consecutive towers for the listed d and index")
        print(" ", *((d, row.compare_cost(d)) for d in points))
        print("  Sharp factors with first witness above the floor at d =", row.test)
        print(" ", *row.sharp)
    assert Q(2300, 3)*Q("0.2078") > 58*(Q("2.56") + Q("1.4878")/8)
    assert Q(999, 1000) > Q(100, 102) + Q(100, 10000)
    assert Q(1, 416*115) - Q(1, 50000) > Q(1, 10**8)
    print("All rational interval checks passed.")
