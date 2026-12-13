// Enumerate W < r^(4-1/16) for all coprime pairs up to 32768.
// Build with g++ -O3 -std=c++20 all_pairs.cpp -o all_pairs
#include <algorithm>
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

static U index_of(U r, U s) { return r*(r-1)/2 + s-1; }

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

// F < 2*bound^4. Every odd prime divisor on a coprime pair is 1 mod 8.
static std::vector<int> primes(int bound) {
    int b = 1;
    while (cube(b) <= 2*fourth(bound)) ++b;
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

struct Root { int p, a; };

static std::vector<Root> roots(int bound) {
    std::vector<Root> out;
    for (int p : primes(bound)) {
        int z = 2;
        while (modpow(z, (p-1)/2, p) != U(p-1)) ++z;
        const U w = modpow(z, (p-1)/8, p), step = w*w % p;
        check(step*step % p == U(p-1));
        U a = w;
        for (int k = 0; k < 4; ++k, a = a*step % p)
            out.push_back({p, int(a)});
    }
    return out;
}

int main(int argc, char **argv) {
    const int bound = argc == 1 ? 32768 : std::stoi(argv[1]);
    if (argc > 2 || bound < 2 || bound > 32768) {
        std::cerr << "usage: all_pairs [limit in 2..32768]\n";
        return 2;
    }
    const auto rad = radicals(2*bound);
    const auto rs = roots(bound);
    U pairs = 0, hits = 0;
    for (int first = 2; first <= bound; first += 512) {
        const int stop = std::min(first+512, bound+1);
        const U offset = index_of(first, 1);
        std::vector<U> rest(index_of(stop, 1)-offset);
        std::vector<std::uint32_t> root(rest.size(), 1);
        for (int r = first; r < stop; ++r) {
            const U a = fourth(r);
            for (int s = 1; s < r; ++s) {
                const U f = a + fourth(s);
                rest[index_of(r,s)-offset] = (f % 2 ? f : f/2);
            }
        }
        for (auto [p, a] : rs) {
            int b = int(U(a)*first % p);
            for (int r = first; r < stop; ++r, b += a) {
                if (b >= p) b -= p;
                if (!b) continue;
                for (int s = b; s < r; s += p) {
                    const U idx = index_of(r,s)-offset;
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
                    check(h < (U(1) << 31));
                    rest[idx] = u;
                    root[idx] = h;
                }
            }
        }
        for (int r = first; r < stop; ++r) {
            const auto cap = weight_cutoff(r);
            for (int s = 1; s < r; ++s) {
                if (std::gcd(r,s) != 1) continue;
                ++pairs;
                const U idx = index_of(r,s)-offset;
                const U u = rest[idx], v = integer_sqrt(u);
                const U h = U(root[idx]) * (v*v == u ? v : 1);
                const U f = fourth(r) + fourth(s), d = f/(h*h);
                const bool both_odd = ((r & s & 1) != 0);
                check(d*h*h == f && (both_odd ? d % 16 == 2 : d % 8 == 1));
                const U mag = rad[r]*rad[s]*rad[r-s]*rad[r+s]/(both_odd ? 2 : 1);
                if (Wide(mag)*mag > cap/d) continue;
                std::cout << r << ',' << s << ',' << mag << ',' << d << ',' << h << '\n';
                ++hits;
            }
        }
    }
    std::cerr << "limit " << bound << " pairs " << pairs << " hits " << hits << '\n';
}
