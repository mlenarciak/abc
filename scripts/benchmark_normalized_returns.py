"""Cofactor restrictions on Gaussian images of benchmark returns at p^14, p^22 and p^30."""
from fractions import Fraction
from math import gcd, isqrt

from benchmark_lift_lattices import fourth_powers
from benchmark_trace_reciprocity import jacobi
from benchmark_weighted_lifts import divide, mul, norm, oriented, principal_log

# Coefficients in descending powers of x=conj(eta), two steps in the exponent per entry.
# P has even y degrees and Q has odd y degrees. Last entries are the 2-adic divisor,
# the archimedean norm factor, and the determinant factor.
LEVELS = {
    2: ((3,), (1,), 2, 2, 2),
    3: ((105, 3), (35, 9), 8, 19, 152),
    4: ((65835, 2142, 1015), (21945, 5730, 3045), 128, 779, 299 * 779),
}
# Squared lengths of the first accepted vector and first independent accepted vector
# after dividing the Gaussian content. These are minima for the tests in this script.
FLOORS = {
    227: ((17, 617), (2581, 10324), (247153, 295298)),
    483: ((8, 353), (461, 1621), (31513, 93757)),
    739: ((97, 292), (101, 1189), (4957, 46738)),
}
ROW_PRIMES = {227: (613, 794215501), 483: (6358997,), 739: (61,)}


def conjugate(z):
    return z[0], -z[1]


def determinant(a, b):
    return a[0]*b[1] - a[1]*b[0]


def residue(z, modulus):
    return z[0] % modulus, z[1] % modulus


def power(z, n, modulus=None):
    out = (1, 0)
    while n:
        if n % 2:
            out = mul(out, z)
            if modulus:
                out = residue(out, modulus)
        z = mul(z, z)
        if modulus:
            z = residue(z, modulus)
        n //= 2
    return out


def gaussian_content(a, b):
    """The associate of the column gcd with positive real and nonnegative imaginary parts."""
    while b != (0, 0):
        numerator = mul(a, conjugate(b))
        d = norm(b)
        quotient = tuple((2*t+d)//(2*d) for t in numerator)
        prod = mul(quotient, b)
        a, b = b, (a[0]-prod[0], a[1]-prod[1])
    while a[0] <= 0 or a[1] < 0:
        a = mul(a, (0, 1))
    return a


def columns(u, level):
    k = (u*u+1)//2
    y = (u, k-1)
    x = conjugate(y)
    degree = 2*level-3
    P, Q, divisor, _, det_factor = LEVELS[level]
    values = []
    for first_degree, coeffs in enumerate((P, Q)):
        real = imag = 0
        for j, c in enumerate(coeffs):
            t = first_degree+2*j
            a, b = mul(power(x, degree-t), power(y, t))
            real += c*a
            imag += c*b
        values.append((real, imag))
    (pr, pi), (qr, qi) = values
    a = divide((pr-qr, pi-qi), (divisor, 0))
    b = divide((-pi-qi, pr+qr), (divisor, 0))
    assert determinant(a, b) == det_factor*k**(2*degree)
    return a, b


def prove_series_cancellations():
    for level, (P, Q, divisor, _, det_factor) in LEVELS.items():
        for odd_trace in range(1,2*divisor,2):
            columns(odd_trace,level)
        # Coefficients of P(T)P*(T) - Q(T)Q*(T), before dividing by the 2-adic factor.
        for k in range(2*len(P)-1):
            coefficient = sum(P[j]*P[len(P)-1-k+j] - Q[j]*Q[len(Q)-1-k+j]
                              for j in range(len(P)) if 0 <= k-j < len(P))
            assert coefficient == (det_factor*divisor**2 if k == level-2 else 0)
        for A, B, i, j, count in ((P, Q, 3, 1, level-1), (P[::-1], Q[::-1], 1, 3, level-2)):
            for k in range(count):
                assert sum(Fraction(A[n], 4*(k-n)+i) - Fraction(B[n], 4*(k-n)+j)
                           for n in range(min(k+1,len(A)))) == 0


def prove_benchmark_content():
    endpoints = {2: (3, 1, 2), 3: (3*5*7, 3**2, 2**3*19),
                 4: (3**2*5*7*11*19, 3*5*7*29, 13*19*23*41)}
    for level, (P, Q, _, _, det_factor) in LEVELS.items():
        assert (P[0], Q[-1], det_factor) == endpoints[level]

    assert 13*pow(29,227,1024) % 1024 == pow(29,256,1024) == 1
    assert norm(columns(1,2)[0]) % 2 == norm(columns(1,3)[1]) % 2 == 1
    assert 13*pow(29,227,5) % 5 == 2 and pow(29,256,5) == 1
    # The roots ±7 modulo 25 distinguish exponent zero, one, or at least two at 5.
    assert (7*7+1) % 25 == 0
    for u in range(7,50,10):  # Every residue 2 mod 5 modulo 25, with odd representatives.
        for level, expected in ((2, (1,1)), (3, (5,1)), (4, (5,5))):
            cols = columns(u,level)
            common = tuple(gcd(25, *(a+root*b for a,b in cols)) for root in (7,-7))
            assert common == expected

    def evaluations(u, q, root):
        assert (root*root+1) % q == 0
        a,b = columns(u,4)[0]
        return (a+root*b) % q, (a-root*b) % q

    assert evaluations(13,13,5) == (10,3)
    step = pow(29,256,41)
    assert step == 37 and pow(step,5,41) == 1
    trace_classes = (40,4,25,23,31)
    first_column = (29,15,16,16,15)
    for j, (trace, value) in enumerate(zip(trace_classes,first_column)):
        u = 13*pow(29,227+256*j,82) % 82  # Odd representative for the integer columns.
        assert u % 41 == trace and evaluations(u,41,9) == (value,value)
    print('All-row Gaussian contents 1, 1+2i, 5 passed the endpoint and residue checks.')


def remove_common_primes(n, a):
    while (d := gcd(n, a)) > 1:
        n //= d
    return n


def allowed_line(z, line, q, exponent):
    if norm(z) % q == 0:
        return False
    unit = residue(mul(line, conjugate(z)), q)
    return power(unit, exponent, q)[1] == 0


class CofactorTests:
    def __init__(self, u, level, known):
        self.k = (u*u+1)//2
        a, b = columns(u, level)
        self.content = gaussian_content(a, b)
        a, b = divide(a,self.content), divide(b,self.content)
        self.det = determinant(a,b)
        self.lines = []
        for q in sorted(set(known) | {5,13,19,23,41}):
            if self.det % q:
                continue
            e, rest = 0, self.det
            while rest % q == 0:
                e, rest = e+1, rest//q
            line = residue(a,q) if residue(a,q) != (0,0) else residue(b,q)
            assert norm(line) % q != 0
            group_order = q - (1 if q % 4 == 1 else -1)
            exponent = group_order//gcd(8,group_order)
            direct = None
            if q <= 61:
                direct = {(x,y) for x in range(q) for y in range(q)
                          if allowed_line((x,y),line,q,exponent)}
            self.lines.append((q,e,line,exponent,direct))
        self.dyadic = {((i*a[0]+j*b[0]) % 16, (i*a[1]+j*b[1]) % 16)
                       for i in range(16) for j in range(16)}
        P, Q, _, _, _ = LEVELS[level]
        self.norm_factor = P[0]*Q[-1]*norm(self.content)

    def accepts(self, z):
        if residue(z,16) not in self.dyadic:
            return False
        for q,e,line,exponent,direct in self.lines:
            v = z
            while e and v[0] % q == 0 and v[1] % q == 0:
                v = v[0]//q, v[1]//q
                e -= 1
            if e:
                if direct is not None:
                    if residue(v,q) not in direct:
                        return False
                elif not allowed_line(v,line,q,exponent):
                    return False
        n = self.norm_factor*norm(z)
        return jacobi(n,remove_common_primes(self.k,n)) == 1


def check_floors():
    for b, floors in FLOORS.items():
        for level, (first,second) in zip(LEVELS,floors):
            tests = CofactorTests(13*29**b,level,ROW_PRIMES[b])
            assert tests.content == {2:(1,0),3:(1,2),4:(5,0)}[level]
            admitted = []
            for x in range(isqrt(second)+1):
                high_y = isqrt(second-x*x)
                for y in range(-high_y,high_y+1):
                    if (x or y>0) and tests.accepts((x,y)):
                        admitted.append((x*x+y*y, (x,y)))
            admitted.sort()
            length, axis = admitted[0]
            assert length == first
            assert min(n for n,v in admitted if determinant(v,axis)) == second
            print(f'b={b}, level {level}, squared norm of content {norm(tests.content)}, '
                  f'first and independent squared lengths {first}, {second}.')


def check_known_returns():
    cases = ((117,37), (2309,53), (13*11796311,801037), (13*266705269,3229937))
    for u,p in cases:
        k = (u*u+1)//2
        assert k % (p*p) == 0 and k % (p**3) != 0
        s = k//(p*p)
        pi = oriented(u,p)
        for level, (_,_,_,_,det_factor) in LEVELS.items():
            precision = 8*level-2
            index = p**(precision-2)
            X, Y = fourth_powers(u,p**precision)
            lx = principal_log(X,p,precision)//(p*p)
            ly = principal_log(Y,p,precision)//(p*p)
            slope = ly*pow(lx,-1,index) % index
            alpha = mul((p**(8*level-12),0), power(pi,8))
            a, b = columns(u,level)
            images = []
            for r,t in ((index,0),(-slope,1)):
                assert pow(X,r,p**precision)*pow(Y,t,p**precision) % (p**precision) == 1
                images.append(divide((r*a[0]+t*b[0],r*a[1]+t*b[1]),alpha))
            assert determinant(*images) == det_factor*s**(4*level-6)
            tests = CofactorTests(u,level,())
            primitive = [divide(image,tests.content) for image in images]
            assert gaussian_content(*primitive) == (1,0)
            assert all(tests.accepts(v) for v in primitive)
    print('All twelve return-lattice bases passed direct exponentiation, Gaussian division and exact index.')


if __name__ == '__main__':
    prove_series_cancellations()
    prove_benchmark_content()
    assert all(power((a,b),8,16)[1] == 0 for a in range(16) for b in range(16) if (a+b)%2)
    check_floors()
    check_known_returns()
