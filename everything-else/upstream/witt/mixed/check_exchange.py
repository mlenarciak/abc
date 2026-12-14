"""Finite checks for the collision theorem and its residue limitation."""
from check_mixed import lengths, terms


def compare(p, length, cap):
    # Every candidate has weight at most cap. At step a, best[B] gives
    # min weight among all earlier tuples e with A(e)=B and w(e)<=cap.
    if p**max(0,length-4)>4:
        raise ValueError("outside exchange range")
    best = {}
    seen = collisions = strict = 0
    before = None
    d = p*p
    for a in terms(cap,tuple(p**i for i in range(length))):
        w,A = lengths(p,a)
        if before is not None and before >= a[::-1]:
            raise ArithmeticError(("term order",before,a))
        before = a[::-1]
        hit = best.get(A,cap+1) <= w
        stronger = any(best.get(A+delta,cap+1)+delta <= w
                       for delta in range(d,w+1,d))
        if stronger and not hit:
            raise ArithmeticError(("exchange",p,a))
        seen += 1
        collisions += int(hit)
        strict += int(stronger)
        best[A] = min(w,best.get(A,w))
    return seen,collisions,strict


def contenders(p, a):
    """Enumerate all tuples with the specified energy and weight constraint."""
    n,m = lengths(p,a)

    def back(j,w,A):
        if j==0:
            if A<=w:
                yield (A,)
            return
        c = p**j
        for t in range(min(w//c, A//((j+1)*c))+1):
            for f in back(j-1,w-t*c,A-t*(j+1)*c):
                yield f+(t,)

    for delta in range(0,n+1,p*p):
        for f in back(len(a)-1,n-delta,m+delta):
            if f[::-1] < a[::-1]:
                u,B = lengths(p,f)
                if B!=m+delta or u+delta>n:
                    raise ArithmeticError(("bad candidate",f,delta))
                yield f,delta,n-u-delta


def main():
    print(" p length   cap    tuples collisions  higher")
    total = [0]*3
    for p,length,cap in [(2,5,45),(2,6,56),(3,5,114),(5,4,309),(7,4,731)]:
        row=compare(p,length,cap)
        total=[x+y for x,y in zip(total,row)]
        print(f"{p:2d} {length:5d} {cap:5d} {row[0]:9d} {row[1]:10d} {row[2]:7d}",flush=True)
    a = (10,19,22,0,1)
    if lengths(5,a)!=(1280,4975):
        raise ArithmeticError("example")
    found=list(contenders(5,a))
    if found != [((0,0,0,10,0),25,5)]:
        raise ArithmeticError(("example candidates",found))
    print("p=5 at length 5 has no collision but has a rival",found)
    print("PASS",*total)


if __name__ == "__main__":
    main()
