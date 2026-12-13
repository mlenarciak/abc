"""Exact finite checks for the pointwise Gaussian gcd bounds, Python 3 standard library.
No proof inference is made from the size or number of samples.
"""
from collections import Counter
from itertools import product
from math import gcd, isqrt

count = Counter()


def plus(P, Q, p, twist=1):
    if P is None or Q is None:
        return Q if P is None else P
    x, y = P
    a, b = Q
    if a == x:
        if (b+y) % p == 0:
            return None
        l = (3*x*x+twist**2)*pow(2*y, -1, p) % p
    else:
        l = (b-y)*pow(a-x, -1, p) % p
    z = (l*l-a-x) % p
    return z, (l*(x-z)-y) % p


def points(p, twist=1):
    roots = {z*z % p: z for z in range(p)}
    for x in range(p):
        t = (x**3+twist**2*x) % p
        if t in roots:
            for y in {roots[t], -roots[t] % p}:
                yield x, y


def a_multiple(T, a, p):
    assert a and a & (a-1) == 0
    while a > 1:
        T = plus(T, T, p)
        a //= 2
    return T


# Polynomials are dense lists of coefficients in increasing order.
def trim(f):
    while f and not f[-1]:
        f.pop()
    return f


def add(f, g, p):
    h = [0]*max(len(f), len(g))
    for u in (f, g):
        for j, a in enumerate(u):
            h[j] = (h[j]+a) % p
    return trim(h)


def mul(f, g, p):
    h = [0]*(len(f)+len(g))
    for j, a in enumerate(f):
        for k, b in enumerate(g):
            h[j+k] = (h[j+k]+a*b) % p
    return trim(h)


def derivative(f, p):
    return trim([i*a % p for i, a in enumerate(f) if i])


def quotient(f, x, p):
    if not f:
        return []
    out = f[:]
    for j in range(len(f)-1, 0, -1):
        out[j-1] = (out[j-1]+x*out[j]) % p
    assert out[0] == 0
    return out[1:]


# (A,B) represents A(x)+yB(x) on E.
def times(F, G, p):
    A, B = F
    C, D = G
    return (add(mul(A, C, p), mul([0, 1, 0, 1], mul(B, D, p), p), p),
            add(mul(A, D, p), mul(B, C, p), p))


def sum2(F, G, p):
    return tuple(add(f, g, p) for f, g in zip(F, G))


def constant(a, p):
    return (trim([a % p]), [])


def vertical(t, p):
    return ([-t % p, 1], [])


def invert_y(F, p):
    return F[0], [(-a) % p for a in F[1]]


def invariant_derivative(F, p):
    # dx/dz=2y and dy/dz=3x^2+1.
    A, B = F
    real = add(mul([1, 0, 3], B, p),
               mul([0, 2, 0, 2], derivative(B, p), p), p)
    imag = mul([2], derivative(A, p), p)
    return real, imag


def line(U, V, p):
    x, y = U
    a, b = V
    if x == a:
        assert U == V and y
        slope = (3*x*x+1)*pow(2*y, -1, p) % p
    else:
        slope = (b-y)*pow(a-x, -1, p) % p
    return (trim([(y-slope*x) % p, slope]), [p-1]), slope


def miller(T, a, p):
    F = vertical(T[0], p)
    U, rho, j = T, 0, 1
    while j < a:
        F = times(F, F, p)
        V = plus(U, U, p)
        rho *= 2
        if U is not None:
            e = 1
            if V is not None:
                L, slope = line(U, U, p)
                F = times(F, L, p)
                rho += slope
                e = 2
            for _ in range(e):
                F = tuple(quotient(f, U[0], p) for f in F)
        rho %= p
        j *= 2
        U = V
    assert U is None
    assert len(F[0]) == a//2+1 and F[0][-1] == 1
    assert len(F[1]) <= a//2-1
    observed = -F[1][-1] % p if len(F[1]) == a//2-1 else 0
    assert observed == rho
    expected = ([1], [])
    for _ in range(a):
        expected = times(expected, vertical(T[0], p), p)
    assert times(F, invert_y(F, p), p) == expected
    count['Miller normalized norm and Laurent identities'] += 1
    return F, rho


def check_theta(q, a):
    E = [P for P in points(q) if a_multiple(P, a, q) is None]
    assert len(E) == a*a-1
    table = {T: miller(T, a, q) for T in E}
    assert table[(0, 0)] == (([0]*(a//2)+[1], []), 0)
    # Check (8) after pulling the logarithmic derivative down through [a].
    # Each side is compared as a polynomial modulo y^2=x^3+x.
    for j, U in enumerate(E):
        for k, V in enumerate(E):
            T = plus(U, V, q)
            if T is None:
                continue
            if a >= 16 and (j-k) % 17:
                continue
            F, _ = table[T]
            rho = table[U][1]+table[V][1]
            L, _ = line(U, V, q)
            X = vertical(T[0], q)
            left = times(X, invariant_derivative(F, q), q)
            right = times(F, sum2(times(constant(-a, q), L, q),
                                  times(constant(rho, q), X, q), q), q)
            assert left == right, (q, a, U, V, T, left, right)
            count['theta derivative polynomial identities'] += 1
    # Sign symmetry of the normalized functions.
    for T in E:
        assert invert_y(table[T][0], q) == table[(T[0], -T[1] % q)][0]
        count['sign symmetry identities'] += 1


def norm(k):
    return k[0]*k[0]+k[1]*k[1]


def reduce_z(x, k):
    d = norm(k)
    a, b = k
    u, v = x
    # Return coordinates of x/k modulo Z[i] scaled by d.
    return (u*a+v*b) % d, (v*a-u*b) % d


def gaussian_residues(k):
    H = {}
    z = isqrt(norm(k))+1
    for v in product(range(-z, z+1), repeat=2):
        H[reduce_z(v, k)] = v
    assert len(H) == norm(k)
    return list(H.values())


def zlin(a, b, x, y):
    return (a*x[0]+b*y[0], a*x[1]+b*y[1])


def matrix_orbit(A, k, residues):
    a, b, c, d = A
    H = {(reduce_z(zlin(a,b,x,y), k), reduce_z(zlin(c,d,x,y), k))
         for x, y in product(residues, repeat=2)}
    assert len(H) == norm(k)
    count['division-orbit cardinalities'] += 1


def matrix_tests():
    for scale in (10, 16, 23):
        rows = [(a, b) for a in range(scale, 2*scale+1)
                for b in range(1, scale//4+1) if gcd(a, b) == 1]
        matrices = [(a,b,c,d) for (a,b) in rows
                    for c in range(1, scale//4+1)
                    for d in range(scale, 2*scale+1)]
        for x in range(1, isqrt(scale)+1):
            for y in range(isqrt(scale)+1):
                k = x,y
                z = norm(k)
                if z > scale or gcd(z, 6) != 1:
                    continue
                period = z//gcd(x,y)
                assert [j for j in range(1, 3*period+1)
                        if reduce_z((j,0), k) == (0,0)] == [period,2*period,3*period]
                residues = gaussian_residues(k)
                num = 0
                for a,b,c,d in matrices:
                    det = a*d-b*c
                    assert det*16 >= 15*scale*scale
                    assert (reduce_z((det,0), k) == (0,0)) == (det % period == 0)
                    count['matrix determinant divisibility checks'] += 1
                    if det % period == 0:
                        if num < 8:
                            matrix_orbit((a,b,c,d), k, residues)
                        num += 1
                assert num > 0
                count['matrix/contraction blocks'] += 1
        H = sum(1 for _ in matrices)
        assert H > 0


def cyclic_tests():
    for p in (3,5,7,11,13,17):
        pairs = [(x,y,z,t) for x,y,z,t in product(range(p),repeat=4)
                 if (x*t-y*z) % p == 0]
        assert len(pairs) == 1+(p+1)*(p*p-1)
        for x,y,z,t in pairs:
            # One integer matrix followed by simultaneous complex multiplication.
            a,b = 17*x+2*z,17*y+2*t
            c,d = x+24*z,y+24*t
            u,v = 3*a+5*b, 3*b-5*a
            r,s = 3*c+5*d, 3*d-5*c
            assert (u*s-v*r) % p == 0
            count['cyclic-pair preservation checks'] += 1
    for m in range(2, 20):
        cyc = set()
        lines = set()
        for u,v in product(range(m), repeat=2):
            if gcd(m,u,v) != 1:
                continue
            L = tuple(sorted((u*j % m,v*j % m) for j in range(m)))
            lines.add(L)
            cyc.update(product(L,repeat=2))
        predicted = m
        for ell in range(2,m+1):
            if m % ell == 0 and all(ell % j for j in range(2,isqrt(ell)+1)):
                predicted = predicted//ell*(ell+1)
        assert len(lines) == predicted
        assert len(cyc) <= m**3*sum(m%d==0 for d in range(1,m+1))
        count['composite-level line-count tests'] += 1


def conj(a):
    return a[0], -a[1]


def cadd(a,b):
    return a[0]+b[0], a[1]+b[1]


def ctimes(a,b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def scale(s,a):
    return s*a[0], s*a[1]


def det(a,b):
    return a[0]*b[1]-a[1]*b[0]


def transform(a,c,s,x,y):
    return cadd(ctimes(a,x),scale(-s,ctimes(conj(c),y))), cadd(ctimes(c,x),ctimes(conj(a),y))


def pairs(p):
    O = list(product(range(p),repeat=2))
    for s in (-5,-2,-1,1,2,3,7):
        if s % p == 0:
            continue
        hits, bases, units = 0,0,0
        for x,y in product(O,repeat=2):
            h = norm(x)+s*norm(y)
            if h % p:
                continue
            hits += 1
            if det(x,y)%p:
                bases += 1
                units += (norm(x)*norm(y)%p != 0)
            for a,c in [((3,4),(1,2)),((9,-2),(0,3)),((11,-7),(4,-4))]:
                delta = norm(a)+s*norm(c)
                z,w = transform(a,c,s,x,y)
                assert norm(z)+s*norm(w) == delta*h
                count['exact quaternion norm identities'] += 1
        assert hits == p**3+p*p-p
        assert units >= (p-1)**2*(p-3)
        assert bases >= units
        count['Hermitian prime-level counts'] += 1
        if p == 17:
            print(f'p={p}, s={s}, all {hits}, ordinary bases {bases}, bases of Gaussian generators {units}')


def prime_divisors(n):
    d = 2
    while d*d <= n:
        if n%d == 0:
            yield d
        while n%d == 0:
            n //= d
        d += 1
    if n > 1:
        yield n


def norm_classes(h):
    fibers = Counter(norm((a,b)) % h for a,b in product(range(h),repeat=2))
    phi = sum(gcd(j,h)==1 for j in range(h))
    good = [j for j in range(h) if gcd(j,h)==1]
    expected = h
    for p in prime_divisors(h):
        expected = expected//p*(p-1 if p%4 == 1 else p+1)
    assert all(fibers[j] == expected for j in good)
    assert sum(fibers[j] for j in good) >= phi*phi
    assert min(fibers[j] for j in good) >= phi
    count['norm unit fibers'] += len(good)


def hermitian_reduction():
    for a,c in product(range(-3,4),repeat=2):
        if not a:
            continue
        for t,x,y in product([(0,2),(4,1),(-1,6),(2,-9)],repeat=3):
            mixed = ctimes(t,ctimes(x,conj(y)))[0]
            Q = a*norm(x)+c*norm(y)+2*mixed
            x1 = cadd(scale(a,x), ctimes(conj(t),y))
            s = a*c-norm(t)
            assert a*Q == norm(x1)+s*norm(y)
            count['Hermitian diagonalizations'] += 1


def composite_count(m):
    # Compute through the full list of norm fibers, including nonunits.
    fibers = Counter(norm((a,b)) % m for a,b in product(range(m),repeat=2))
    tau = sum(m % j == 0 for j in range(1, m+1))
    assert max(fibers.values()) <= 8*m*tau
    for s in (-12, -3, -1, 0, 1, 2, 6, 25):
        size = sum(t*fibers[-s*r % m] for r,t in fibers.items())
        assert size <= 8*m**3*tau
        count['composite norm congruences'] += 1


def split_check(q):
    from math import lcm
    i = next(x for x in range(q) if (x*x+1) % q == 0)
    d = next(x for x in range(1,q) if pow(x,(q-1)//2,q)==q-1)

    def annihilators(twist):
        rows = list(points(q,twist))
        assert (len(rows)+1) % 4 == 0 and (len(rows)+1) % q
        def orbit(P):
            x = None
            yield x
            x = P
            while x is not None:
                yield x
                x = plus(x,P,q,twist)
        table = {}
        for P in rows:
            iP = (-P[0] % q, i*P[1] % q)
            X, Y = list(orbit(P)), list(orbit(iP))
            p = len(X)
            assert p == len(Y)
            # [Z[i]:Ann(P)] = |<P,iP>|, by the homomorphism theorem.
            size = p*p//len(set(X).intersection(Y))
            assert size <= len(rows)+1 and (len(rows)+1) % size == 0
            assert p*p % size == 0
            table[P] = p,size
        return table
    pos = annihilators(1)
    neg = annihilators(d)
    assert len(pos)+len(neg) == 2*q
    for (a,A),(b,B) in product(pos.values(),neg.values()):
        n = lcm(a,b)
        assert 4*n*n % (A*B) == 0
        assert min(A,B) <= 2*n
        count['opposite signs on actual reductions'] += 1


def quaternion_orbits():
    # Quotients Z[i]/k, with primitive matrices of determinant 0 mod k.
    for k in ((1,2),(2,1),(3,2),(4,1),(5,0),(2,5),(5,4)):
        residues = gaussian_residues(k)
        period = norm(k)//gcd(*k)
        for s in (-2,-1,1,2):
            A = (3,2)
            C = next(c for c in product(range(period),repeat=2)
                     if (norm(A)+s*norm(c))%period==0)
            image = set()
            for X,Y in product(residues,repeat=2):
                U,V = transform(A,C,s,X,Y)
                image.add((reduce_z(U,k),reduce_z(V,k)))
            assert len(image) == norm(k)
            count['Gaussian Smith images for quaternion matrices'] += 1


if __name__ == '__main__':
    for z in ((17,4),(257,8),(257,16),(577,8)):
        check_theta(*z)
    matrix_tests()
    cyclic_tests()
    for p in (3,5,7,11,13,17,19):
        pairs(p)
    for h in range(3,202,2):
        norm_classes(h)
    hermitian_reduction()
    for m in range(2,161):
        composite_count(m)
    for q in (5,13,17,29,37,41,53,61,73,89,97,101,109,113,137,149,157,173,181,193,197):
        split_check(q)
    quaternion_orbits()
    for k in sorted(count):
        print(f'{k}: {count[k]}')
    print('All checks passed.')
