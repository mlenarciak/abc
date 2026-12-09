"""Reproduce the 29-adic mirror calculation in note 40 with NumPy and PARI/GP."""
import os
import subprocess

import numpy as np


P = 29
PERIOD = 8 * P
MODULUS = P**4
CHI8 = (0, 1, 0, -1, 0, -1, 0, 1)


def square_character_counts(q):
    """Sum the Legendre symbol (t/q) in each residue class t modulo 232."""
    square_counts = np.zeros(PERIOD, dtype=np.int64)
    last_root = (q - 1) // 2
    for start in range(1, last_root + 1, 500_000):
        roots = np.arange(start, min(start + 500_000, last_root + 1), dtype=np.int64)
        squares = (roots * roots) % q
        square_counts += np.bincount(squares % PERIOD, minlength=PERIOD)
    # Each nonzero square occurs once on the half interval.
    counts = []
    for t, squares in enumerate(square_counts):
        total = (q - 1 + (-t) % PERIOD) // PERIOD
        counts.append(2 * int(squares) - total)
    assert sum(counts) == 0
    return counts


def mirror_components(q):
    f = 8 * q
    counts = square_character_counts(q)
    residues = []
    for i in range(1, P - 1, 2):
        # j^(29^3) is the Teichmüller lift modulo 29^4.
        omega = [pow(j, i * P**3, MODULUS) for j in range(P)]
        assert sum(omega) % MODULUS == 0
        inner = [sum(k * omega[(s + k * f) % P] for k in range(P)) for s in range(P)]
        numerator = 0
        for t, count in enumerate(counts):
            weight = 0
            for j in range(8):
                r = t + j * q
                weight += CHI8[r % 8] * inner[r % P]
            numerator += count * weight
        numerator %= MODULUS
        assert numerator % P == 0
        residues.append(numerator // P)
    return residues


def check_small_conductors():
    for q in (17, 41):
        f = 8 * q
        squares = {j * j % q for j in range(1, q)}
        expected = []
        for i in range(1, P - 1, 2):
            numerator = 0
            for n in range(1, P * f + 1):
                if n % q and n % P:
                    legendre = 1 if n % q in squares else -1
                    numerator += n * CHI8[n % 8] * legendre * pow(n % P, i * P**3, MODULUS)
            assert numerator % P == 0
            expected.append(numerator // P * pow(f, -1, P**3) % P**3)
        assert mirror_components(q) == expected


def signed_interval_prefix(q, m):
    """Entry k sums (v/q) over 1 <= v < k*q/m."""
    squares_per_interval = np.zeros(m, dtype=np.int64)
    last_root = (q - 1) // 2
    for start in range(1, last_root + 1, 500_000):
        roots = np.arange(start, min(start + 500_000, last_root + 1), dtype=np.int64)
        squares = (roots * roots) % q
        squares_per_interval += np.bincount(m * squares // q, minlength=m)
    prefix = [0]
    for k, count in enumerate(np.cumsum(squares_per_interval), 1):
        prefix.append(2 * int(count) - (k * q - 1) // m)
    assert prefix[-1] == 0
    return prefix


def check_first_wild_layer(q, tame_values):
    """Compute each B_1 modulo (zeta_29 - 1)^2 using signed interval counts."""
    m = 8 * P**2
    prefix = signed_interval_prefix(q, m)
    legendre_m = 1 if pow(m, (q - 1) // 2, q) == 1 else -1

    def wild_exponent(j):
        return (pow(j, P - 1, P**2) - 1) // P * pow(P - 1, -1, P) % P

    linear = 0
    for i, tame in zip(range(1, P - 1, 2), tame_values):
        constant = linear = 0
        for j in range(1, m, 2):
            if j % P == 0:
                continue
            weight = legendre_m * CHI8[q % 8] * CHI8[j % 8] * pow(q * j, i, P)
            term = weight * prefix[m - j]
            constant += term
            linear += term * (wild_exponent(q) + wild_exponent(j))
        assert constant % P == tame % P
    assert linear % P == 7
    print("The primitive first wild Bernoulli value is 7*(zeta_29 - 1) modulo its square.")


def check_class_action(q):
    """Specialize the level-two Stickelberger element at every possible scalar."""
    size = P**3
    m = 8 * size
    prefix = signed_interval_prefix(q, m)
    legendre_m = 1 if pow(m, (q - 1) // 2, q) == 1 else -1
    lifts = [pow(j, P**2, size) for j in range(P)]
    inverse_lifts = [pow(j, 27, size) for j in lifts]
    exponents = {}
    for residue in lifts[1:]:
        for exponent in range(P**2):
            exponents[residue] = exponent
            residue = residue * (1 + P) % size
    assert len(exponents) == (P - 1) * P**2

    constant = linear = quadratic = 0
    for j in range(1, m, 2):
        if j % P == 0:
            continue
        residue = q * j % size
        weight = legendre_m * CHI8[q % 8] * CHI8[j % 8] * inverse_lifts[residue % P]
        term = weight * prefix[m - j]
        exponent = exponents[residue]
        constant += term
        linear -= exponent * term
        quadratic += (exponent * (exponent + 1) // 2) * term
    assert (constant % size, linear % (P**2), quadratic % P) == (19546, 631, 4)
    roots = []
    for y in range(0, size, P):
        if (constant + linear * y + quadratic * y**2) % size == 0:
            roots.append(1 + y)
    assert roots == [5917]
    assert pow(30, 204, size) == 5917
    print("The arithmetic generator acts by 5917 modulo 29^3.")


def check_field():
    code = """
{
  my(p=29, q=80420113, D=2*q, f=4*D, u=13*29^3, K=bnfinit(x^2-D,1));
  if(vector(13,k,lift(Mod(bernfrac(2*k),p))) != [5,28,9,28,26,23,6,9,9,13,25,8,27],
    error("regularity"));
  if(!isprime(q) || u^2+1 != 625*D || K.disc != f || kronecker(f,p) != 1, error("field"));
  if(bnfcertify(K) != 1 || K.no != 1144, error("class group"));
  my(e=quadunit(f));
  if(component(e,2) != u || component(e,3) != 25 || norm(e) != -1, error("unit"));
  my(expected=[[1,1],[2,2],[3,2],[4,2]]);
  for(n=2,5, my(v=select(t->t>0, apply(z->valuation(z,p),bnrinit(K,p^n).cyc)));
    if(v != expected[n-1], error("ray group")));
  my(w=sqrt(D+O(29^8)));
  for(j=0,1, my(z=(-1)^j*w, special=(1-1/p)*K.no*log(u+25*z)/z);
    if(lift(special+O(29^3)) != 7569, error("split class-number residue")));
  print("Field, fundamental unit, class number, four ray groups and both split embeddings verified.");
}
"""
    proc = subprocess.run([os.environ.get("GP", "gp"), "-fq"], input=code,
                          text=True, capture_output=True, check=True)
    if proc.stderr or "verified." not in proc.stdout:
        raise RuntimeError(proc.stderr or proc.stdout)
    print(proc.stdout.strip())


if __name__ == "__main__":
    check_field()
    check_small_conductors()
    values = mirror_components(80_420_113)
    expected = [13172, 8223, 18479, 23002, 13884, 11446, 3910,
                21015, 11264, 1151, 6190, 22595, 17459, 19546]
    assert values == expected
    assert all(v % P for v in values[:-1])
    assert values[-1] % P == 0 and values[-1] % (P**2) != 0
    slope = (7569 + values[-1]) // P % P
    assert slope == 7
    digit = -(7569 // P**2) * pow(slope, -1, P) % P
    assert 1 + P * digit == 204
    # For the pure characters of conductor 29 this is 29 B_1, not B_1.
    for i in range(1, P - 1, 2):
        numerator = sum(j * pow(j, i * P**3, MODULUS) for j in range(1, P))
        if i == 27:
            assert numerator % P != 0
        else:
            assert numerator % P == 0 and numerator % (P**2) != 0
    print("B(1, chi omega^i) modulo 29^3, i = 1, 3, ..., 27")
    print(values)
    print("The 29-adic valuation of the relative class number of K(zeta_29) is 1.")
    print("The simple 29-adic zero satisfies s = 204 modulo 841.")
    check_first_wild_layer(80_420_113, values)
    check_class_action(80_420_113)
