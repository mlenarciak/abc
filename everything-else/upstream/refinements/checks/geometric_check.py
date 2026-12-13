#!/usr/bin/env python3
"""Exact arithmetic checks for the geometric stop-loss note. Python 3 stdlib."""
from fractions import Fraction as F
from decimal import Decimal, localcontext


def harmonic(j):
    return sum((F(1, i) for i in range(2, j + 1)), F(0))


def coefficient(j):
    h = harmonic(j)
    return (F(1, 3) + (h * h + F(2, 3) * h) / (j - 1),
            F(3, 8) * (1 - h / (j - 1)),
            F(1, 2) - (1 + F(3, 2) * h) / (j - 1))


def count_bounds():
    # log 2 has the rapidly converging series 2 atanh(1/3).
    def log_two_upper(k=16):
        t = F(1, 3)
        return 2 * (sum(t**(2*i+1) / (2*i+1) for i in range(k))
                    + t**(2*k+1) / (2*k+1) / (1-t*t))
    def exp_floor(x, n):
        y = F(x)/n
        return (1+y+y*y/2)**n
    assert 1 + harmonic(63) - 6*log_two_upper() > F('.568')
    assert exp_floor('.568', 4) * F('.568') >= 1
    assert exp_floor('.088', 1) * F('.916') >= 1
    assert exp_floor('1', 64) * F('.368') >= 1
    assert exp_floor('2.48', 64) * (1-F('.916')) >= 1
    assert F('.568') * F('.368') <= F('.210')
    assert F('.568') * F('.368')**2 <= F('.077')
    assert F('1.211') + F('.077') * (F('2.48')-F('.916')) <= F('1.332')
    assert 3 * F('1.332') < 4
    assert F('1.002') - F('2.918') / 10000 >= F('1.001')
    assert F('4.008') - F('2.918') == F('1.09')
    # Directly enumerate truncated geometric sums for small toy boxes.
    # Take integer slot sizes j, in units of log(2), so q_j=2^(-j^2).
    checked = 0
    for nmax in (1, 3, 5, 25):
        pmf = {0: F(1)}
        for j in range(1, 8):
            new = {}
            for y, t in pmf.items():
                for m in range(nmax+1):
                    w = y + j*m
                    new[w] = new.get(w, 0) + t * F(1, 2**(j*j*m))
            pmf = new
            total = sum(pmf.values())
            for b in (-8, -3, -1, 0, 1, 2, 4, 7, 11, 20, 34, 57, 91):
                z = sum(v * (w-b) for w,v in pmf.items() if w>b)
                assert z*log_two_upper() <= total * j * F(2)**(-b)
                checked += 1
    print("PASS  finite geometric boxes,", checked, "exact comparisons, analytic margins")


def arithmetic():
    # Worst balances at A/H = 0,1. The transfer is affine in A/H.
    for a in range(2):
        assert F('1.002') * (1 - a) + F('1.09') * (a + 2) == F('3.182') + F('.088') * a
        assert 1 + 8 + 4 * (1 - a) + F(31, 3) * (2 + a) <= 40
    assert F('3.182') + F('.088') == F('3.27')
    assert F('3.182') - F('1.09') == F('2.092')
    eta = F(1, 16)
    assert (F('2.092') + F('2.18') * eta) / F('35.968') + F(43, 10**10) <= eta
    assert F('3.27') / F('52.568') + F(42, 10**10) <= eta
    assert (F('2.092') + F('2.18') * eta) / 35 > eta
    assert F('3.27') / 52 > eta
    for T in (10**12, 10**15 + 13):
        for epsilon in (F(1, 8), F(1, 36), F(1, 53)):
            tau = F(1, 10**6)
            d = F('.2725') * epsilon + 2 * tau
            b0 = F('.545') * epsilon
            for e in range(1, 80):
                q = max(0, int(T * (F(e - 1, 2) - 2 * d * e)))
                effective = F(max(0, q - 3 * int(T * tau / 4)), T)
                assert effective >= F(e - 1, 2) - (b0 + 5*tau) * e
                assert effective >= (F(1, 2) - 2*b0) * (e-1) - 5*tau*e
    print("PASS  degree losses, repeated factors, log s at least 33.4 and 50")


def optimum():
    a, b, c = coefficient(10)
    A, B, C = coefficient(11)
    assert c > 0 and C > 0
    t2 = (B - b) / (a - A)  # t^2/V
    assert t2 == F(320072445, 945567361)
    assert a - b/t2 > 0 > A - B/t2
    r = F(3, 8)/t2 - F(2, 3)
    g = (harmonic(10)**2 - r * harmonic(10)) / 9
    assert r == F(376549681, 853526520)
    assert g == F(272172251, 853526520)
    assert 1 + r + g == a + b/t2 == A + B/t2 == F(125187371, 71127210)
    h = F(0)
    active = []
    for j in range(2, 65):
        h += F(1, j)
        margin = r*h + g * (j-1) - h**2
        assert margin >= 0
        if not margin:
            active.append(j)
        if j >= 10:
            assert 2*h - r + F(1, j+1) <= g * (j+1)
    assert active == [10, 11]
    assert F(1, 11) + F(1, 12) < g
    # Mathlib Real.pi_gt_d20 and Real.pi_lt_d20
    lower = F('3.14159265358979323846')
    upper = lower + F(1, 10**20)
    square = 9*(1+r+g)**2*t2/6
    assert F('3.94001753')**2 < square*lower**2 < square*upper**2 < F('3.94001754')**2
    with localcontext() as ctx:
        ctx.prec = 18
        q = square * lower**2
        estimate = (Decimal(q.numerator) / Decimal(q.denominator)).sqrt()
    print("PASS  dual certificate, active cutoffs", active, "and coefficient", estimate)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O so assertions check all inequalities")
    count_bounds()
    arithmetic()
    optimum()
