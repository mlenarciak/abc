"""Check the label distributions and character costs in Note 33 over binary vector spaces."""
from fractions import Fraction


def parity(x):
    return x.bit_count() % 2


def transform(rows, x):
    return sum(parity(row & x) << i for i, row in enumerate(rows))


def forms(k):
    rows = [1 << i for i in range(k)]
    yield "identity", rows
    if k >= 2:
        rows = [1 << (i ^ 1) if i < 2 * (k // 2) else 1 << i for i in range(k)]
        yield "hyperbolic blocks", rows
        rows = [1 << i for i in range(k)]
        rows[0], rows[1] = 3, 1
        yield "nonalternating mixed", rows


def quad(x, t):
    return sum(((x >> (2*j)) & 3) == 3 for j in range(t)) % 2


def fourier(mask, h):
    return [Fraction(sum((-1)**parity(a & x) for a in mask), h) for x in range(h)]


def check_rectangles(k):
    h = 2**k
    labels = range(h)
    for name, rows in forms(k):
        assert len({transform(rows, b) for b in labels}) == h
        for t in range(k//2 + 1):
            H, spare = 2**t, 2**(k - 2*t)
            A = [a for a in labels if quad(a, t) == 0]
            D = [b for b in labels if quad(transform(rows, b), t) == 0]
            pairs = len(A) * len(D)
            passing = sum(parity(a & transform(rows, b)) == 0 for a in A for b in D)
            mu = Fraction(2*passing - pairs, pairs)
            assert len(A) == len(D) == spare * H*(H+1)//2
            assert mu == Fraction(H+3, spare*(H+1)**2)
            norm_a, norm_d = [sum(map(abs, fourier(mask, h))) for mask in (A, D)]
            assert norm_a == norm_d == Fraction(H+1, 2)
            assert norm_a*norm_d*Fraction(h*h, pairs) == H*H
            if t == k//2 and name == "identity":
                print(f"k={k}: full {(h*h+h)//2}/{h*h}, quadratic rectangle {passing}/{pairs}, cost {H*H}")
        for c in range(k+1):
            A = [x for x in labels if x % (2**c) == 0]
            count = sum(parity(a & transform(rows, b)) == 0 for a in A for b in labels)
            mu = Fraction(2*count, len(A)*h) - 1
            cost = sum(map(abs, fourier(A, h))) * Fraction(h, len(A))
            assert cost == h*mu == 2**c


def check_arbitrary(k):
    h = 2**k
    subsets = []
    for mask in range(1, 1 << h):
        A = [x for x in range(h) if mask & (1 << x)]
        hat = fourier(A, h)
        subsets.append((A, hat, sum(map(abs, hat))))
    for A, hat, norm_a in subsets:
        for D, _, norm_d in subsets:
            signed = sum(hat[b] for b in D)
            assert abs(signed) <= min(norm_a, norm_d)
            assert norm_a * norm_d >= abs(signed)
            assert norm_a * norm_d >= signed * signed
            assert signed*signed <= Fraction(len(A)*len(D), h)


if __name__ == "__main__":
    for dim in range(8):
        check_rectangles(dim)
    for dim in range(4):
        check_arbitrary(dim)
    print("All checks passed.")
