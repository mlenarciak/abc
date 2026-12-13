"""Pure-integer replay for the signed Gaussian decomposition and exterior multiplicities."""

from math import gcd, isqrt

TARGET = 26 * 29**739
EXCESS_LIMIT = 1000000


def word(a, r):
    f = 1 + a*r
    x, y, z, d = 1, 0, 0, 1
    for digit in (a, a*f**3, a*f, a*f*f):
        x, y, z, d = x*digit+y, x, z*digit+d, z
    p = x*x + y*y
    off = x*z + y*d
    return (a*f**4+r)*p+2*off, p, x, y


def integer_root(n, k):
    guess = 1 << ((n.bit_length()+k-1)//k)
    while True:
        better = ((k-1)*guess+n//guess**(k-1))//k
        if better >= guess:
            assert guess**k <= n < (guess+1)**k
            return guess
        guess = better


def hensel_roots(p, exponent):
    if exponent == 0:
        return (0,)
    root, modulus = 1, p
    for _ in range(1, exponent):
        error = (root*root-TARGET*root-1)//modulus
        correction = -error * pow(2*root-TARGET, -1, p) % p
        root += modulus*correction
        modulus *= p
    both = (root, (TARGET-root)%modulus)
    assert len(set(both)) == 2
    assert all((v*v-TARGET*v-1)%modulus == 0 for v in both)
    return both


def even_residue(x, modulus):
    return x+(x%2)*modulus


def root_classes(e, j):
    m, n = 13**(4*e), 29**(4*j)
    residues = []
    for x in hensel_roots(13, 4*e):
        for y in hensel_roots(29, 4*j):
            v = x + m*((y-x)*pow(m, -1, n)%n) if n > 1 else x
            residues.append(v)
    return residues


def admissible_supports():
    bound = integer_root(2*TARGET, 16)
    rows = []
    total = 0
    for j in (0, 1):
        e = 0
        while (g := 13**e*29**j) <= bound:
            total += 1
            residues = root_classes(e, j)
            modulus = g**4
            evens = [even_residue(x, modulus) for x in residues]
            r_min = min(min(r, 2*modulus-r) or 2*modulus for r in evens)
            if 2*r_min <= bound+1:
                w_min = 1+integer_root(TARGET*r_min**9//(27*g**25), 25)
                rows.append((g, e, j, residues, r_min, w_min))
            e += 1
    return total, rows


def projections():
    tests = []
    for p in range(3, 150, 2):
        if any(p%d == 0 for d in range(2, isqrt(p)+1)):
            continue
        hit_a, hit_r = set(), set()
        for a in range(p):
            for r in range(p):
                f = (1+a*r)%p
                f2, f4 = f*f%p, pow(f, 4, p)
                x = ((1+a*a*f*f2)**2+(a*f)**2)%p
                y = a*(1+f+a*a*f4)%p
                d = (1+a*a*f4)%p
                t = (a*f4+r)*(x*x+y*y)+2*y*(f2*x+d)
                if t%p == TARGET%p:
                    hit_a.add(a)
                    hit_r.add(r)
                if p <= 31:
                    assert t%p == word(a,r)[0]%p
        tests.append((p, hit_a, hit_r))
    return tests


def candidates(start, step, limit, tests, index):
    if start <= 0:
        start += step
    if start > limit:
        return []
    size = 1+(limit-start)//step
    possible = bytearray(b'\1')*size
    for test in tests:
        p, allowed = test[0], test[index]
        if step%p == 0:
            if start%p not in allowed:
                return []
            continue
        for k in range(min(p, size)):
            if (start+k*step)%p not in allowed:
                possible[k::p] = b'\0'*(1+(size-1-k)//p)
        if 1 not in possible:
            return []
    return [start+k*step for k, keep in enumerate(possible) if keep]


def exact_bracket(fixed, sign, fix_a):
    def evaluate(n):
        a,r = (fixed, sign*2*n) if fix_a else (2*n, sign*fixed)
        return word(a,r)[0]
    hi = 1
    while evaluate(hi) < TARGET:
        hi *= 2
    lo = 1
    while lo < hi:
        mid = (lo+hi)//2
        if evaluate(mid) < TARGET:
            lo = mid+1
        else:
            hi = mid
    assert evaluate(lo) > TARGET and (lo == 1 or evaluate(lo-1) < TARGET)


def check_excess(rows):
    tests = projections()
    all_a, all_r = set(), set()
    for g, _, _, residues, _, _ in rows:
        limit = 2*g*EXCESS_LIMIT
        a_residues = {(TARGET-r)%g for r in residues}
        for a in a_residues:
            all_a.update(candidates(even_residue(a,g), 2*g, limit, tests, 1))
        modulus = g**4
        for sign in (-1, 1):
            signed_tests = [(p, aa, {(sign*r)%p for r in rr}) for p,aa,rr in tests]
            for r in residues:
                start = even_residue((sign*r)%modulus, modulus)
                for mag in candidates(start, 2*modulus, limit, signed_tests, 2):
                    all_r.add((sign, mag))
    for a in sorted(all_a):
        for sign in (-1, 1):
            exact_bracket(a, sign, True)
    for sign, mag in sorted(all_r):
        exact_bracket(mag, sign, False)
    return len(all_a), len(all_r)


def controls():
    count = 0
    for a in range(2, 32, 2):
        for r in range(-30, 32, 2):
            if not r:
                continue
            f = 1+a*r
            t = (a*f**4+r)//2
            m = t*t+f**4
            trace, p, x, y = word(a,r)
            u = trace//2
            assert x == (1+a*a*f**3)**2+(a*f)**2
            assert y == a*(1+f+a*a*f**4)
            assert (t*(x*x-y*y)+2*f*f*x*y, f*f*(x*x-y*y)-2*t*x*y) == (u,1)
            assert u*f*f-t == 2*m*x*y and u*t+f*f == m*(x*x-y*y)
            assert gcd(f,p) == gcd(f,a-r)
            assert gcd(f**4,p) == gcd(f**4,r*r+1)
            assert pow(abs(f),16) < 2*trace < 54*abs(f)**25//abs(r)**9+1
            count += 1
    assert all(word(a,a)[0]%29 != 0 for a in (2,26))
    return count


if __name__ == '__main__':
    total, rows = admissible_supports()
    assert total == 121 and len(rows) == 31
    assert [max(e for _,e,j,_,_,_ in rows if j==k) for k in (0,1)] == [15,14]
    w_min = min(row[-1] for row in rows)
    assert w_min == 21687025977707186036145351122612416606533109
    q_min = min(w*w//(g*g) for g,_,_,_,_,w in rows)
    assert q_min > 10**65
    a_count, r_count = check_excess(rows)
    assert (a_count, r_count) == (193, 1)
    print(f'{controls()} Gaussian controls. {len(rows)} of {total} supports survive the height.')
    print(f'Exterior mass >= {w_min}. Fourth-power excess > 10^65.')
    print(f'First-power excess exceeds {EXCESS_LIMIT}. Exact final brackets: '
          f'{a_count} positive A values at both signs and {r_count} signed R values.')
