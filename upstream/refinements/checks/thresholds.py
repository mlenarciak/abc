"""Independent exact checks of the parameters in Note 00A. Python 3.11+."""

from fractions import Fraction as Q
from math import ceil, factorial


def log_interval(value, terms=24):
    """Enclose log(value) via 2 atanh(t), for 1 < value <= 2."""
    assert 1 < value <= 2
    t = (value - 1) / (value + 1)
    lo = 2 * sum(t**(2*i+1) / (2*i+1) for i in range(terms))
    hi = lo + 2 * t**(2*terms+1) / ((2*terms+1) * (1-t*t))
    return lo, hi


def main():
    if not __debug__:
        raise SystemExit("Run without -O so assertions check all inequalities")
    lo2, hi2 = log_interval(Q(2))
    a, b = log_interval(Q(5, 4))
    lo10, hi10 = a + 3*lo2, b + 3*hi2
    assert 50*lo2 > Q("34.6573")
    assert Q("23.025") < 10*lo10 < 10*hi10 < Q("23.026")
    assert 9*hi10 < Q("20.73")
    assert Q("20.73") + Q(59, 10000) < Q("20.74")
    old_eta = Q(64000, 170667)
    assert old_eta < Q(3, 8)
    assert 50*92332*hi2 < 1200000/Q(3, 8)
    assert 1200000/old_eta + 11 < 50*92333*lo2
    assert 50*39*hi2 < 590*lo10
    assert 8*(110000000*(1+Q(1,10**10))+Q(1,10**10)) <= 10**9
    assert 23**8 >= 2*43*125*factorial(10)
    assert 23 + Q("2.568") <= Q(5,4)*23
    assert Q("2.568") - Q(".004") == Q("2.564")
    assert Q("2.564") - Q("2.18") == Q(".384")
    assert 59*Q("2.564") - Q("20.74") > 130
    assert 59*Q(".384") - Q("20.74") == Q("1.916")
    assert 59*Q("3.27") == Q("192.93")
    assert 59*Q("2.092") == Q("123.428")
    assert 59*8*(Q("2.18") + Q("4.36")/8) == Q("1286.2")
    assert Q("1.09") * 2 == Q("2.18")
    assert Q("2.18") + Q("4.36")/8 == Q("2.725")
    assert (1380-Q("20.74"))/59 >= Q("23.026")

    def index(t):
        return ceil((59*max(t, Q("23.026")) + Q("20.74"))/(50*lo2))

    for t, d, m in [(Q("23.025"), 11, 40), (Q("33.1"), 16, 57)]:
        assert (t + Q(".384")) / d >= Q("2.092")
        assert index(t) == m
        # The lower bounds H >= 2^24, 2 log x >= H - log 170 suffice.
        assert (3*Q(1,2)-Q(4,d))*2**24 > Q(3,2)*169 + 4*376
        assert (2-Q(4,d)-Q(1,2))*2**24 > 2*169 + 4*376
    assert (Q("348.45") + Q(".384")) / 16 >= Q("21.8")
    assert index(Q("348.45")) == 594
    for p in range(1, 150):
        for q in range(1, 150):
            m = max(40, (12862000*q-1)//(346573*p) + 1)
            assert m == max(40, ceil(Q(12862000*q, 346573*p)))
            t = Q("21.8")*q/p - Q(".384")
            assert index(t) <= m
            if (p, q) == (1, 16):
                assert m == 594

    print("Original interface 92333. Revised indices 40, 57 and 594.")
    print("All 22201 positive rational parameter tests passed.")


if __name__ == "__main__":
    main()
