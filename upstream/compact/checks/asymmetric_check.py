"""Independent arithmetic and finite-tail checks for Note 00D. Python 3, stdlib.

Sublevel counting and the asymptotic statements themselves are proved in Lean.
Never form an integer at tower height. Test all tower constants below the final
exponentiation, using exact fractions.
"""

from fractions import Fraction as F
from itertools import product
from math import floor, prod


def comparison() -> None:
    assert F("1.986")**108 > 145*10**30
    assert 100000 * F("1.986") == 198600
    assert 100001 * F("1.986") <= 100000 * F("1.9861")
    for left, right in ((225, 447), (65, 130), (F("224.01"), 445)):
        assert left * F("1.9861") < right
    assert F(32, 6400) + F(336, 100000) < F("0.01")
    assert 446*22401 < 10**7 < 447*22401
    # In fact 1 < 145*10^570 / 2^1900 < 5/3. Keep the 3 log(2) term.
    assert 2**1900 < 145*10**570
    assert 435*10**570 < 5*2**1900
    for k in range(129):
        n = (1900 + 108*k + 49)//50
        m = 100000 * 2**k
        assert 50*(n-1) < 1900+108*k <= 50*n
        assert 3*(145*10**30*m**108) < 5*2**(50*n)
        assert 22401*446*2**k < 100*m
    assert (446//2, 446//2 - 1) == (223, 222)


def slots() -> int:
    """Compare direct finite sums with the telescoping Laplace formula.

    q plays the role of exp(-1/Z). The direct sum enumerates each possible
    tuple of exponents on the positive slots of a single input.
    """
    trials = 0
    for p, cap, s, q in product((2, 3), (1, 2, 3), (2, 3, 4), (F(1, 2), F(4, 5))):
        def mass(delta):
            return sum(q**sum((j+delta)*p**j*v
                               for j, v in enumerate(tail, 1))
                       for tail in product(range(cap+1), repeat=s-1))

        def factor(j):
            x = q**(j*p**j)
            y = q**((j+4)*p**j)
            return (1-x) * (1-y**(cap+1)) / ((1-y)*(1-x**(cap+1)))

        assert mass(4)/mass(0) == prod(map(factor, range(1, s)))
        assert prod(F(j, j+4) for j in range(1, s)) == F(24, s*(s+1)*(s+2)*(s+3))
        trials += 1
    return trials


def tickets() -> int:
    """Check restoring affine orders and all rounded multiplicity budgets."""
    trials = 0
    for m in (1000, 1001, 100000, 100003, 2345678):
        s = m*m
        u, tau = F(1, m), F(1, s)
        for t in (s**3 + 2, s**3 + 31, 10*s**5 + 13):
            d = t-2  # in units of p^(s-1)
            ep = u*d
            j = t//s**2
            assert 3*j+1 <= tau*t
            for strong in (True, False):
                a, b, c = ((F(1, 2)-u, F(1, 2)-2*u, F(1)) if strong
                           else (F(1, 4), F(1, 16), F(1, 16)))
                loss = (4*a-3*c-b)/(s-4)
                eps = (c-b-s*loss)/(2*c)
                assert (F(1, 2)-eps/4)*2*c-loss == a
                assert a*d-5 >= (F(1, 2)-2*u if strong else F(1, 5))*t
                nominal, delta = (2*t, F(1, 8)+u) if strong else (t//16, 8*u)
                for e in (*range(1, 33), 37, 127, s-1, s, 3*s):
                    base = b*e-c
                    assert (F(e-1, 2)-eps*e)*2*c-e*s*loss == base
                    if e >= 2:
                        strike = F(3 if e == 2 else 4, 7)*d
                        assert (e*a-base)*d >= strike + (e-1)*ep/2 + 1
                    end = ((F(1, 2)-3*u)*e-1 if strong else F(e-1, 32))*t
                    assert max(0, base*d-5*e*s) >= end
                    q = max(0, floor(nominal*(F(e-1, 2)-2*delta*e)))
                    assert q <= max(0, end-e*tau*t)
                    assert q <= e*t
                    assert max(0, q-3*j) >= nominal*(F(e-1, 2)-2*delta*e)-tau*t*e
                    trials += 1
    return trials


def balance() -> int:
    """Recompute the cost comparison with independent normalized heights."""
    trials = 0
    for m, numerator, part, share in product(
            (100000, 999983), range(11), range(7), range(9)):
        u, tau = F(1, m), F(1, m*m)
        b = 1-tau*F(numerator, 10)
        a = b*F(part, 6)
        radical_price = (224*u+336*tau)+(64*u+64*tau)*a
        rab = (1-radical_price)*F(share, 8)/32
        rc = 1-radical_price-32*rab
        # The limiting (non-strict) case of the putative bad inequality.
        lower = (F(1, 2)-4*u-2*tau)*(a+b)-rab+(1-rc)/32-u-3*tau
        top = (1+a)/2+2*u*(1-a)+4*tau
        assert lower-top-tau == (b-1+tau)/2+(4*u+2*tau)*(1-b) >= 0
        trials += 1
    return trials


if __name__ == "__main__":
    comparison()
    print("PASS 129 tower comparisons,", slots(), "finite transforms,",
          tickets(), "orders and quotas,", balance(), "height comparisons")
