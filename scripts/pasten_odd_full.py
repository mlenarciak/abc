"""Finite exact checks for the odd-step estimate in Note 96."""
from fractions import Fraction as F
from math import gcd, isqrt, comb
from random import Random
from pasten_square_obstruction import projective, ceildiv, val

rng = Random(260901327)


def synthetic(q, C=2):
    p = next(a for a in range(1,7) if (C*a*a-1) %7 == 0)
    for j in range(1, q):
        p = next(p + k*7**j for k in range(7)
                 if (C*(p+k*7**j)**2-1) % 7**(j+1) == 0)
    p += 7**q
    while any(p % s == 0 for s in range(2, isqrt(p)+1)):
        p += 7**q
    return C*p*p, p, 7, q


def mixed(V, Q, q):
    count = 0
    for d in range(1, 23):
        if gcd(d, Q) != 1:
            continue
        for j in range(-120, 121):
            n = d+j*Q
            if not n or gcd(n, d) != 1 or abs(n) < d or n*n > V*d*d:
                continue
            A = sum(comb(q, k)*n**(q-k)*(-d)**k*V**(k//2)
                    for k in range(q+1))
            G = gcd(n*n, V)
            assert A and A % (Q**q * G**((q-1)//2)) == 0
            assert abs(A) <= 2**q * abs(n)*d**(q-1)*V**((q-1)//2)
            companion = sum(comb(q, k)*n**(q-k)*(-d)**k*V**((k+1)//2)
                            for k in range(q+1))
            div = gcd(n, V)*G**((q-1)//2)
            assert companion and companion % (Q**q*div) == 0
            assert abs(companion) <= 2**q*d**q*V**((q+1)//2)
            denom = d*d*V//G
            assert denom**q*4**q*V*gcd(n,V)**2 >= Q**(2*q)*G
            assert denom**q * 4**q * G * n*n >= Q**(2*q)*d*d*V
            count += 1
    return count


def grid(V, p, Q, q, m):
    K = (m+2)*q
    vals = []
    cells = []
    labels = []
    mode = rng.randint(0, 3)
    for i in range(m):
        v = i + m * rng.randint(-1, 1)
        if mode == 0:
            k = 0
        elif mode == 1:
            k = (2*v+m*q//2)//(m*q)
        else:
            k = rng.randint(-2, 2)
        d = rng.choice([u for u in range(1, 3*Q) if gcd(u, p*Q) == 1])
        a = (pow(p, -k, Q) * d) % Q
        while a % p == 0:
            a += Q
        f = F(a, d)*F(p)**k
        if mode == 0:
            f = F(1)
        assert val(f, p) == k and (f.numerator-f.denominator) % Q == 0
        lo = ceildiv(-(m+2)*v, m)
        hi = ceildiv(-(m+2)*(v-1), m)
        assert hi-lo >= 1
        for x in (lo, hi):
            assert 0 <= m*q*x+K*v < K+m*q
            vals.append(F(V)**x*f**K)
        l = F(lo, m+2) + F(q*k, 2)
        r = F(hi, m+2) + F(q*k, 2)
        cells.append((l, r, k % 2, f*f*F(V)**(-k)))
        labels.append(k % 2)
    C = V//(p*p)
    cube_loss = 1
    for u in range(2, 1+isqrt(C)):
        mult = 0
        while C % u == 0:
            C //= u
            mult += 1
        if mult:
            cube_loss *= u**((mult-1)//2)
    assert projective(vals)*2**K*cube_loss**(K//q) >= Q**K
    cover = set()
    for l, r, eps, _ in cells:
        shift = F(eps,2)
        left = (m+2)*(l-shift)
        right = (m+2)*(r-shift)
        assert left.denominator == right.denominator == 1
        for j in range(int(left), int(right)):
            assert j % (m+2) not in cover
            cover.add(j % (m+2))
    assert len(cover) == m+2
    return len(set(labels)) == 2


def scalar(q):
    count = 0
    for denominator in (8, 13, 30, 43):
        for i in range(3*denominator):
            a = F(i, 2*denominator)
            for j in range(3*denominator):
                b = F(j, 2*denominator)
                half = F(1,2)
                t = max(half+min(a,half), b)
                T = max(half+min(b,half), a, t)
                slack = t+(T-t)/q-half
                assert slack >= max(a,b)/q
                assert slack >= a/3+max(0,b-a)/q
                assert slack >= max(a,b)/3 - (F(1,3)-F(1,q))/2
                if b>a:
                    for mass in (F(0),F(1,6),F(1,3)):
                        assert t-half >= a/3+mass*(b-a-half)
                count += 1
    return count


def main():
    rows = [(117**2+1, 37, 3, 3)]
    rows.extend(synthetic(q) for q in (3, 5, 7, 9))
    rows.extend(synthetic(q,C) for q,C in [(5,18),(7,32),(9,128),(7,2738),(9,2738)])
    total_mixed = total_grids = two_parities = 0
    for V, p, Q, q in rows:
        assert (V-1) % Q**q == 0 and p**6 >= V**2
        assert val(V, p) == 2 and isqrt(V)**2 != V
        total_mixed += mixed(V, Q, q)
        for m in range(2, 17):
            for _ in range(25):
                total_grids += 1
                two_parities += grid(V, p, Q, q, m)
    print("V, p, Q, q", rows)
    print("mixed arithmetic", total_mixed)
    print("endpoint grids", total_grids, "with both parities", two_parities)
    print("scalar cases", sum(scalar(q) for q in (3, 5, 7, 9)))


if __name__ == "__main__":
    main()
