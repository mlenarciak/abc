// Enumerate W < r^(4-1/16) for odd admissible pairs up to 32768.
// Build with g++ -O3 -std=c++20 quartic_sieve.cpp -o quartic_sieve
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using Wide = __uint128_t;

static void check(bool b) {
    if (!b) throw std::logic_error("quartic sieve invariant");
}

static U fourth(U a) { return (a*a)*(a*a); }
static U cube(U a) { return a*a*a; }

static U modpow(U a, int n, int p) {
    U v = 1;
    for (; n; n >>= 1, a = a*a % p)
        if (n & 1) v = v*a % p;
    return v;
}

// All odd numbers not divisible by three have order index n/3.
static int value(int i) { return 3*i + (i & 1) + 1; }
static U index_of(U i, U j) { return i*(i-1)/2 + j; }

// A 1024-bit array, most significant limb first. All powers below are
// at most (2^15)^64, so schoolbook multiplication has room to spare.
using Limbs = std::array<U, 16>;

static Limbs power(Wide x, int n) {
    Limbs a{};
    a.back() = 1;
    while (n--) {
        Limbs b{};
        for (int j = 0; j < 2; ++j) {
            U digit = U(x >> (64*j)), carry = 0;
            if (!digit) continue;
            for (int i = 15; i >= j; --i) {
                Wide sum = Wide(a[i])*digit + b[i-j] + carry;
                b[i-j] = U(sum);
                carry = U(sum >> 64);
            }
            check(carry == 0 && (j == 0 || !a[0]));
        }
        a = b;
    }
    return a;
}

static Wide weight_cutoff(U r) {
    const Limbs limit = power(r, 63);
    Wide ok = 0, reject = Wide(fourth(r))*fourth(r);
    while (ok + 1 < reject) {
        Wide mid = (ok + reject)/2;
        if (power(mid, 8) < limit) ok = mid;
        else reject = mid;
    }
    return ok;
}

static std::vector<U> radicals(int end) {
    std::vector<U> rad(end+1, 1);
    for (int p = 2; p <= end; ++p)
        if (rad[p] == 1)
            for (int a = p; a <= end; a += p) rad[a] *= p;
    return rad;
}

// F/2 < bound^4. A prime divisor on an admissible pair must be 1 mod 8.
static std::vector<int> primes(int bound) {
    int b = 1;
    while (cube(b) <= fourth(bound)) ++b;
    std::vector<bool> composite(b+1);
    for (int a = 2; a*a <= b; ++a)
        if (!composite[a])
            for (int n = a*a; n <= b; n += a) composite[n] = true;
    std::vector<int> out;
    for (int p = 17; p < b; p += 8)
        if (!composite[p]) out.push_back(p);
    return out;
}

static U integer_sqrt(U u) {
    U h = static_cast<U>(std::sqrt(static_cast<double>(u)));
    while (h*h > u) --h;
    while ((h+1)*(h+1) <= u) ++h;
    return h;
}

int main(int argc, char **argv) {
    const int bound = argc == 1 ? 32768 : std::stoi(argv[1]);
    if (argc > 2 || bound < 3 || bound > 32768) {
        std::cerr << "usage: quartic_sieve [limit in 3..32768]\n";
        return 2;
    }
    const auto rad = radicals(2*bound);
    int m = 0;
    while (value(m) <= bound) ++m;
    std::vector<U> rest(index_of(m, 0));
    std::vector<std::uint32_t> root(rest.size(), 1);
    for (int i = 1; i < m; ++i) {
        const U a = fourth(value(i));
        for (int j = 0; j < i; ++j)
            rest[index_of(i,j)] = (a + fourth(value(j)))/2;
    }
    for (int p : primes(bound)) {
        // Each solution is an odd power of a primitive eighth root.
        int z = 2;
        while (modpow(z, (p-1)/2, p) != U(p-1)) ++z;
        const U w = modpow(z, (p-1)/8, p), step = w*w % p;
        check(step*step % p == U(p-1));
        U a = w;
        for (int k = 0; k < 4; ++k, a = a*step % p) {
            // r = s + 2d where d = (a-1)s/2 modulo p.
            const int start = (int(a) - 1 + (a % 2 == 0 ? p : 0))/2;
            const int inc = 2*start % p;
            for (int s = 1, d = start; s < bound; s += 2, d += inc) {
                if (d >= p) d -= p;
                if (s % 3 == 0 || !d) continue;
                for (int r = s+2*d; r <= bound; r += 2*p) {
                    if (r % 3 == 0) continue;
                    const U idx = index_of(r/3, s/3);
                    U u = rest[idx];
                    check(u % p == 0);
                    U h = root[idx];
                    u /= p;
                    bool odd = true;
                    while (u % p == 0) {
                        if (odd) h *= p;
                        odd = !odd;
                        u /= p;
                    }
                    check(h < (1UL << 31));
                    rest[idx] = u;
                    root[idx] = h;
                }
            }
        }
    }
    U pairs = 0, hits = 0;
    for (int i = 1; i < m; ++i) {
        const int r = value(i);
        const auto cap = weight_cutoff(r);
        for (int j = 0; j < i; ++j) {
            const int s = value(j);
            if (std::gcd(r,s) != 1) continue;
            ++pairs;
            // At most two prime factors with multiplicity can remain.
            const U idx = index_of(i,j);
            const U u = rest[idx], v = integer_sqrt(u);
            const U h = U(root[idx]) * (v*v == u ? v : 1);
            const U f = fourth(r) + fourth(s);
            const U d = f/(h*h);
            check(d*h*h == f && d % 16 == 2);
            const U mag = rad[r]*rad[s]*rad[r-s]*rad[r+s]/2;
            if (Wide(mag)*mag > cap/d) continue;
            std::cout << r << ',' << s << ',' << mag << ',' << d << ',' << h << '\n';
            ++hits;
        }
    }
    std::cerr << "limit " << bound << " pairs " << pairs << " hits " << hits << '\n';
}
