"""An exact rational certificate for the polynomial packing estimate.

Run with Python 3, with assertions enabled. No external packages or
floating point arithmetic are used. Polynomial coefficients run upwards.
"""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run without -O")

one = [Q(1)]
z = [Q(0), Q(1)]
Dcoeff = [182221, 22553, 4612, 1392]
Wcoeff = [99187, 11612, 2667, 849]
Tcoeff = [1435820, 266810, 105317, 55104, 33448, 22277, 15808, 11750,
          9046, 7161, 5797, 4781, 4004, 3399, 2918, 2526]


def add(x, y):
    a = [Q(0)] * max(len(x), len(y))
    for p in (x, y):
        for i, t in enumerate(p):
            a[i] += t
    return a


def scale(x, c):
    return [v*c for v in x]


def mul(x, y):
    res = [Q(0)] * (len(x) + len(y) - 1)
    for i, t in enumerate(x):
        if t:
            for j, u in enumerate(y):
                if u:
                    res[i+j] += t*u
    return res


def derivative(x):
    return [i*x[i] for i in range(1, len(x))]


def integral(x):
    return sum(2*x[i]/(i+1) for i in range(0, len(x), 2))


def moment(w, a, b):
    return integral(mul(w, mul(a, b)))


def log_unit(t, n=26):
    """Lower and upper bounds on log(t) for 1 <= t <= 2."""
    assert 1 <= t <= 2
    unit = 1 << 84
    m = (t*unit).__floor__()
    v = Q(m-unit, m+unit)
    lo = 2*sum(v**(2*i+1)/(2*i+1) for i in range(n))
    return lo, lo + 2*v**(2*n+1)/(1-v*v) + Q(1, unit)


def log_bounds(t):
    assert isinstance(t, Q) and t > 0
    j = t.numerator.bit_length() - t.denominator.bit_length()
    if t < Q(2)**j:
        j -= 1
    a, b = log_unit(t/Q(2)**j)
    c, d = log_unit(Q(2))
    return a + min(j*c, j*d), b + max(j*c, j*d)


def lower(t):
    return log_bounds(t)[0]


def upper(t):
    return log_bounds(t)[1]


def show(name, value, digits=10):
    x = value*10**digits
    if "upper" in name:
        k, symbol = x.__floor__()+1, "<"
    else:
        k, symbol = x.__ceil__()-1, ">"
    assert k >= 0
    print(name, symbol, f"{k//10**digits}.{k%10**digits:0{digits}d}")


L = [one, z]
for j in range(1, 8):
    L.append(scale(add(scale(mul(z, L[j]), 2*j+1), scale(L[j-1], -j)), Q(1, j+1)))


def profile(coeff):
    p = []
    eps = Q(0)
    for j, c in enumerate(coeff, 1):
        p = add(p, scale(L[2*j], Q(c, 10**6)))
        eps += Q(abs(c), 10**6)
    assert eps < Q(1, 4)
    return p, eps


d, ed = profile(Dcoeff)
w, ew = profile(Wcoeff)
D = add(one, d)
W = add(one, w)
mu = scale(D, Q(1, 2))
assert integral(mu) == 1
g = mul([1, 0, -1], W)


# The entropy is 2-log(2) + ent. Only a lower bound on ent is needed.
def mean_log_upper(p, eps, terms=20):
    power, value = one, Q(0)
    for n in range(1, terms+1):
        power = mul(power, p)
        value += (-1)**(n+1)*integral(mul(mu, power))/n
    return value + eps**(terms+1)/((terms+1)*(1-eps))


ent = sum(Q(2*c, 10**6*2*j*(2*j+1)) for j, c in enumerate(Dcoeff, 1))
ent -= mean_log_upper(d, ed) + mean_log_upper(w, ew)
show("Entropy correction lower bound", ent)

# Divide F*(1-F) by 1-z^2 exactly.
F = [Q(1, 2)] + [t/(i+1) for i, t in enumerate(mu)]
num = mul(F, add(one, scale(F, -1)))
p = num[:-2]
for j in range(2, len(p)):
    p[j] += p[j-2]
assert mul([1, 0, -1], p) == num
A, term = Q(0), p
for j in range(17):
    A += integral(term)
    term = mul(term, scale(w, -1))
A += integral(p)*ew**17/(1-ew)
show("Energy upper bound", A)

# Orthogonalize the derivatives with weight (1-z^2)W.
basis, norms, lam = [], [], []
k = len(Tcoeff)
for j in range(1, k+1):
    y = [Q(0)]*j + [Q(1)]
    for v, m in zip(basis, norms):
        y = add(y, scale(v, -moment(g, derivative(y), derivative(v))/m))
    y[0] -= integral(mul(mu, y))
    assert integral(mul(mu, y)) == 0
    assert all(moment(g, derivative(v), derivative(y)) == 0 for v in basis)
    m = moment(g, derivative(y), derivative(y))
    assert m > 0
    basis.append(y)
    norms.append(m)
    lam.append(moment(mu, y, y)/m)
assert all(x > 0 for x in lam)
assert sum(lam) < A

# Half-angle parametrization of the packing polynomial degrees and roots.
t = [Q(r, 10**7) for r in Tcoeff]
rho = [2*x/(1+x*x) for x in t]
a = [x*x/(1-x*x) for x in t]
assert all(0 < x < 1 for x in rho)
for r, h in zip(rho, a):
    assert r*r*(1+2*h)**2 == 4*h*(1+h)
cost = 2*(A-sum(x*y for x, y in zip(lam, rho)))
assert 0 < cost < 1
show("Effective distance upper bound", cost)


# The weights are decreasing and supermultiplicative.
# Checking one period suffices by geometric extension.
r = [Q(1)] + [h/(1-sum(a)) for h in a]


def weight(i):
    return r[k]**(i//k)*r[i % k]


assert all(0 < weight(i+1) < weight(i) for i in range(k))
assert all(weight(i+j) >= weight(i)*weight(j) for i in range(k) for j in range(k))
Z = sum(r[:-1])/(1-r[k])
rate = upper(Z) - sum(a[i-1]*lower(r[i]) for i in range(1, k+1))
sep_rate = sum((1+x)*lower(1+x)-x*upper(x) for x in a)
assert sep_rate > Q(110178, 10**6)
gain = ent - upper(cost) - rate
show("Joint rate upper bound", rate)
show("Separate rate lower bound", sep_rate)
show("Net gain lower bound", gain)
assert ent > Q(573650818, 10**10)
assert A < Q(5308055170, 10**10)
assert cost < Q(8955240772, 10**10)
assert rate < Q(1097157445, 10**10)
assert gain > Q(579955084, 10**10)

# Final implications with a strict margin.
assert 1+Q(5799, 100000) > upper(Q(2*10**6, 694306))
assert 1+Q(5799, 100000) > upper(Q(288057, 100000))
assert 1+Q(5799, 100000) > 2*upper(Q(67889, 40000))
print("PASS: packing base below .694306, abc lower constant above 6.7889")
