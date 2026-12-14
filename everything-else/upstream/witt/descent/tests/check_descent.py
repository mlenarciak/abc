#!/usr/bin/env python3
"""Check the decimal constants by exact arithmetic and independent label sums."""
from fractions import Fraction as Q
from math import factorial

# name, v, g, prime lower bound, N, degree slope, upper D, B_t cap, offset
ROWS = (
    ("prescribed", 2, 4, 79, 108, "9.15712", "8.661451", "75.835", "-.464"),
    ("prescribed", 2, 4, 101, 108, "9.15712", "8.661451", "75.787", "-.461"),
    ("counting", Q(1,2), 2, 43, 60, "2.98686", "2.727001", "18.927", "-.083"),
    ("counting", Q(1,2), 2, 101, 60, "2.98686", "2.727001", "18.844", "-.069"),
    ("squares", 2, 4, 3, 4, "14.87261", "45/8", "37.796", "-.256"),
    ("squares", Q(1,2), 2, 3, 4, "4.41531", "27/16", "9.945", "-.112"),
    ("quartics", 2, 4, 3, 7, "11.94561", "657/98", "48.204", "-.415"),
    ("quartics", Q(1,2), 2, 3, 7, "3.66033", "405/196", "13.189", "-.199"),
    ("cubics", 2, 4, 7, 7, "11.86633", "1305/196", "42.572", "-.192"),
    ("cubics", Q(1,2), 2, 7, 7, "3.62069", "801/392", "11.548", ".007"),
)

def part(x):
    return max(0, x)

def exp_lower(x):
    assert 0 <= x < 10
    return sum(x**j/factorial(j) for j in range(60))

def exp_upper(x):
    return exp_lower(x) + x**60/factorial(60)/(1-x/61)

def ramp(r,j):
    t = min(r//2, (r+2)//(2*j))
    return t*(r+2) - j*t*(t+1)

def check(name, v, g, p, n, slope, cost, avg, off):
    v = Q(v)
    a, d, b, offset = map(Q,(slope, cost, avg, off))
    f = Q(1,n)
    origin, width = 3*v, 3*v/4
    left = int(n <= 7)
    base = n*(1+left)-2
    t = base+1
    extra = 0 if left else 2
    blocks = (n-2)//3
    jump = g*(2 if p == 3 else 1)
    charges = [origin] + [origin+2*g+jump*(i//3) for i in range(n-1)]
    def reduced(x):
        return 2*g*part(1-x) + jump*sum(
            part(1-(3*j+1)*x) for j in range(1,blocks+1))
    def schedule(x):
        assert f <= x <= 1
        if x <= Q(1,4):
            w = [part(1-i*x)-part(1-(i+1)*x) for i in range(n)]
            assert sum(w)==1 and min(w)>=0 and w[0]==x==max(w)
            mass = Q(1)
            z = sum(c*m for c,m in zip(charges,w))
        else:
            mass = 4*(1-x)/3
            z = mass*sum(charges[:4])/4
        assert z == origin*mass + reduced(x)
        return z, mass

    # Integrate the reduced polygon in two ways.
    pts = sorted({f, Q(1)} | {Q(1,j) for j in range(4,n+1)})
    def value(x):
        z,w = schedule(x)
        return z-origin*w
    area = sum((x-y)*(value(x)+value(y))/4 for x,y in zip(pts[1:], pts))
    assert area == (g*(1-f)**2/2 + jump*sum(
        (1-(3*j+1)*f)**2/(4*(3*j+1)) for j in range(1,blocks+1)))
    assert area + (1-f)*origin <= d

    # Rational logarithm comparisons for the large ranks.
    hi = Q({4:"1.3862944", 7:"1.9459102", 60:"4.09435", 108:"4.68214"}[n])
    lo = Q({4:"1.38629", 7:"1.94591", 60:"4.09433", 108:"4.68212"}[n])
    assert exp_lower(hi)>n and exp_upper(lo)<n
    assert a*(1-f*(1+hi))>=d+f*width
    assert 2*d+left*schedule(f)[0]+extra <= f*base*(width+a*lo)
    if not left:
        assert 4*d <= f*base*(width+a*lo)
    if p == 3:
        assert pow(16,-1,3)==1 and 5*pow(64,-1,3)%3==2
    else:
        assert 2*(2+blocks)<p

    # Exact low-rank costs, including the first diagonal multiplier.
    assert origin <= a+extra
    F = [Q(0),origin]
    for r in range(2,base+1):
        grid = [schedule(Q(2*i,r+2)) for i in range(1,r//2+1)]
        factor = max(1,r-sum(w for z,w in grid[1:]))
        exact = sum(z for z,w in grid) + origin*factor
        num = (2*origin*(3*r*(r+2)+min(3*(r+2),4*r)) +
               6*(2*g*ramp(r,1) + jump*sum(
                   ramp(r,3*j+1) for j in range(1,r//6+1))))
        assert exact == num/(6*(r+2))
        assert exact <= a*r+extra
        F.append(exact)

    # S is the upper bound on the prefix average. Use the independent
    # recurrence rather than the fixed precision table in Lean.
    S = (Q(9) if p==3 else Q(15,2))*v
    pair = 6*v*p/(p-1)
    assert 3*v+pair < 100
    for j in range(3,t+1):
        q = j//2
        old = 3*v+q*pair if j%2==0 else (q+1)*pair
        dmax = min(old,S+2*F[j-1]/(j-1))
        assert dmax < 100
        S += (dmax-S)/j
    assert S <= b
    assert exp_upper(1+offset+b/(2*a)) < t+Q(1,2)
    print(f"PASS {name:10}  v={str(v):>3}  p>={p:3}  N={n:3}  t={t:3}  "
          f"B_t<={avg}  2A={2*a}  offset={off}")

if __name__ == "__main__":
    for params in ROWS:
        check(*params)
