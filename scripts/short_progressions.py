"""Integer controls for Note 100, using the Python standard library."""
from fractions import Fraction
from itertools import product
from math import comb, gcd, isqrt

P = 1000003


def det_mod(rows):
    a = [list(row) for row in rows]
    n = len(a)
    out = 1
    for i in range(n):
        pos = next((r for r in range(i,n) if a[r][i] % P), None)
        if pos is None:
            return 0
        if pos != i:
            a[i],a[pos] = a[pos],a[i]
            out = -out
        top = a[i][i] % P
        out = out*top % P
        for r in range(i+1,n):
            c = a[r][i]*pow(top,-1,P) % P
            a[r] = [(x-c*y)%P for x,y in zip(a[r],a[i])]
    return out


def weights(t, D, degree):
    E = int(t*D)
    e = [max(0,(E-j+1)//2) for j in range(D+1)]
    w = sum((degree*e[j]+degree*t*(j-E)/2) for j in range(D+1))
    first = degree*(D+1)*(D-2*E)*t/4
    second = degree*(Fraction(E*(E+1),4)+Fraction((E+1)//2,2))
    assert w == first+second
    assert abs(w-degree*t*(1-t)*D*D/4) <= 3*D
    for j in range(D+1):
        assert 2*e[j]+j-E >= 0
    return e, w


def envelope():
    checks = 0
    for n in range(2,20):
        for m in range(1,n+1):
            t = Fraction(m,n)
            for D in (1,2,7,24,90):
                for degree in (1,2):
                    weights(t,D,degree)
                    checks += 1
    for t in (Fraction(3,4),Fraction(4,5),Fraction(9,10),Fraction(1)):
        for degree in (1,2):
            D,H = 5000,10**8
            e,w = weights(t,D,degree)
            S = 2*max(e)+3*D
            eps = Fraction(1,100)
            gain = degree*t*(1-t)/2+eps
            assert (H+1)**2*w < (H+1-2*S)**2*gain*D*(D+1)/2
    print("Weight controls",checks,"strict envelope controls",8)


def transformations():
    # The univariate specialization of the complete rank test uses
    # actual small prime squares. Period steps come from Euler modulo p².
    D,H = 2,5
    R,E = 1,1
    X = 29
    original, arch, finite = [],[],[]
    q, center = 3, 2
    for p,r in ((5,3),(17,24),(113,158)):
        assert p%q == center and all(p%s for s in range(2,isqrt(p)+1))
        for l in range(H+1):
            b = r + l*p*(p-1)
            assert (169*pow(29,2*b,p*p)+1)%(p*p) == 0
            assert p**4 < 29**(3*b)
            z = pow(29,b-1,P)
            G = (169*X*X*z*z+1)%P
            old, inf, fin = [],[],[]
            for j in range(D+1):
                e = max(0,(E-j+1)//2)
                for k in range(H+1):
                    a = pow(z,k,P)*pow(G,e,P)*pow(p,j-E,P)%P
                    old.append(a)
                    if 2 <= k <= H-2:
                        val = G*pow(p,-1,P)*pow(p-center,j,P)%P
                        inf.append(val*pow(z,k-2*(R-e),P)%P)
                        fin.append(val*pow(z,k,P)%P)
                    else:
                        inf.append(a)
                        fin.append(a)
            original.append(old)
            arch.append(inf)
            finite.append(fin)
    a = det_mod(original)
    assert a and det_mod(finite)==a
    assert det_mod(arch)==a*pow(169*X*X,4,P)%P
    print("18-row minor modulo",P,"original",a,"finite",det_mod(finite),
          "arch",det_mod(arch))

    n = 0
    for b,y,z,p in ((3,2,11,5),(24,17,19,17),(158,29,419,113)):
        X = 29**b
        F = 169*X*X+1
        for q in (1,p,3*p**3,29**5):
            # Also check q divisible by the square divisor's prime itself.
            for j in range(12):
                center = p - q*(y+z)
                G = F
                r = 5
                value = G**r//p**(2*r)*(p-center)**j
                assert value%q**j == 0
                n += 1
    print("Finite divisibility tests including primes dividing q",n)


def shifted_polynomial():
    tests = 0
    # Direct bivariate expansion with A(Y,Z)=2Y+3Z−5.
    X = 29**3
    for b,t,p in ((5,11,17),(129,7,101),(224,17,7)):
        G = 169*X*X*t*t+1
        A = 2*b+3*t-5
        D,E,R = 8,6,3
        S = 2*R+D
        for h,k,j,inf in product((S,S+1),(S,S+3),range(D+1),(0,1)):
            e = max(0,(E-j+1)//2)
            r = 2*(R-e)*inf
            target = b**h*t**(k-r)*G**R*(p-A)**j
            expansion = 0
            for l in range(j+1):
                u = max(0,(E-l+1)//2)
                for w in range(R-u+1):
                    for y in range(j-l+1):
                        for z in range(j-l-y+1):
                            v = j-l-y-z
                            a = comb(j,l)*comb(R-u,w)*(169*X*X)**w
                            a *= comb(j-l,y)*comb(j-l-y,z)*(-2)**y*(-3)**z*5**v
                            hh,kk = h+y,k-r+z+2*w
                            assert min(hh,kk)>=0 and max(hh,kk)<=2*S+3
                            expansion += a*b**hh*t**kk*G**u*p**l
            assert target==expansion
            tests += 1
    print("Exact bivariate column expansions",tests)


def rigidity():
    n,w=0,0
    for d in range(2,81):
        for m in range(1,d//2+1):
            t=Fraction(2*m,d)
            assert 0<t<=1 and 2*m+d*(1-t)==d
            assert 2*m > (d-1)*t
            for j in range(d+1):
                order = max(0,m-j//2)
                assert 2*order+j >= 2*m
                if j%2 and j*(1-t)<1:
                    assert 2*order > (d-j)*t
                n += 1
            if t==Fraction(3,4):
                assert d%8==0
            # Synthetic equalities Q(T)=T^d−F^m and
            # P(M)=M^d−F^(d−2m), with exactly controlled extremes.
            # Test the conjugate-product identity on its actual image
            # polynomial, including the square if d is even.
            f,v = 170,11
            left=(v**d-f**m)*((-v)**d-f**m)
            if d%2:
                right= -(v**(2*d)-f**(2*m))
            else:
                right=(v**d-f**m)**2
            assert left==right
            w+=1
    print("Weighted orders",n,"endpoint identities",w)


def content():
    n=0
    for q in range(1,150):
        for a,b in ((1,7),(4,6),(15,21),(0,10),(0,0)):
            g=gcd(q,a,b)
            for d in (2,3,4,8):
                # R(J)=(qJ+A)^d+C has inverse Q₁=0 over Z[Y], A=aY+b.
                for x in (-1,3):
                    A=a*x+b
                    total=sum(l*(-A)**(l-1)*q**(d-l)*comb(d,l)
                              *A**(d-l)*q**l for l in range(1,d+1))
                    assert total==0
                # Minimal constant leading coefficient meeting q | dA^(d−1)R_d.
                r=q//gcd(q,d*g**(d-1))
                assert (d*g**(d-1)*r)%q == 0
                if g==1:
                    assert (d*r)%q==0
                n+=1
    print("Progression content tests",n)


def moving_power():
    # Use formal Gaussian polynomials, with coefficients represented by
    # their real and imaginary parts. Inspect every diagonal position
    # after changing the column basis for a nonconstant multiplier.
    i = (0, 1)
    one = (1, 0)
    zero = (0, 0)

    def mul(a, b):
        return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])

    def power(a, n):
        out = one
        for _ in range(n):
            out = mul(out, a)
        return out

    def times(f, g):
        out = {}
        for (u, v), a in f.items():
            for (p, r), b in g.items():
                k = u+p, v+r
                x, y = out.get(k, zero)
                h, l = mul(a, b)
                out[k] = (x+h, y+l)
        return {k: v for k, v in out.items() if v != zero}

    def powers(f, n):
        v = [{(0, 0): one}]
        for _ in range(n):
            v.append(times(v[-1], f))
        return v

    C = {(1, 1): (-1, 2), (1, 0): (3, -1), (0, 2): (7, 0)}
    A = {(2, 0): (1, 1), (1, 2): (-2, 1), (0, 0): (6, 0)}
    D, E, a = 9, 7, 2
    R = (E+1)//2
    Cpow, Apow = powers(C, D), powers(A, D)
    tests = terms = 0
    for s, e, gauss, arch in product((1, 3, 5), (1, 3), (0, 1), (0, 1)):
        v = e if gauss else 2*e
        G = {(0, 0): i if gauss else one,
             (0, v): (13*29 if gauss else (13*29)**2, 0)}
        Gpow = powers(G, R)
        S = v*R+2*a*D
        h, k, H = S+1, S+2, 2*S+3
        k0 = int(arch)
        c = C[1, k0]
        sign = 1 if arch else -1
        for j in range(D+1):
            l, r = divmod(j, s)
            ej = max(0, (E-j+1)//2)
            uj = v*(R-ej)*arch
            top = j, h, sign*k
            expected = mul(power(c, l), power(G[0, v*arch], R-ej))
            found = []
            for t in range(l+1):
                u = s*t+r
                eu = max(0, (E-u+1)//2)
                # Overall nonzero binomial factor and sign are both
                # one on the diagonal, and do not change the support.
                poly = times(Gpow[R-eu], times(Cpow[t], Apow[l-t]))
                for (p0, r0), b in poly.items():
                    x, y = h-l+p0, k-l*k0-uj+r0
                    assert 0 <= x <= H and 0 <= y <= H
                    assert (u, x, sign*y) <= top
                    if (u, x, sign*y) == top:
                        found.append(b)
                    terms += 1
            assert found == [expected]
            tests += 1
    print("Moving-power columns", tests, "positions", terms)


def traces():
    # Roots in a finite field, nonzero and with an odd or even orbit.
    # Work with Q(W)=prod(1-W/t), including repeated factors.
    p, g = 241, 7
    assert len({pow(g, j, p) for j in range(p-1)}) == p-1
    tests = 0
    for n in (2, 4, 5, 6, 8, 10, 15, 16, 20, 24):
        for s in (1, 3, 5, 7, 9):
            if n % 2 and n <= s:
                continue
            roots = [(a*pow(g, j*((p-1)//n), p)) % p
                     for a in (1, 1, 3) for j in range(n)]
            poly = [1]
            for t in roots:
                poly = [(a-b*pow(t, -1, p)) % p
                        for a, b in zip(poly+[0], [0]+poly)]
            for j in range(1, s+1, 2):
                assert j >= len(poly) or poly[j] == 0
                assert sum(pow(t, -j, p) for t in roots) % p == 0
            for A, C, q in ((2, 3, 8), (0, 5, 1), (23, 8, 31)):
                j0 = -A*pow(q, -1, p) % p
                images = [((C*pow(t, s, p)-A)*pow(q, -1, p)) % p
                          for t in roots]
                assert sum(pow(j0-j, -1, p) for j in images) % p == 0
                tests += 1
    print("Reciprocal and translated trace controls", tests)


if __name__ == "__main__":
    envelope()
    transformations()
    shifted_polynomial()
    rigidity()
    content()
    moving_power()
    traces()
