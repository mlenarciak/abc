// Counts for the paper. All comparisons use integers.
// c++ -std=c++17 -O3 -fopenmp census.cpp -o census && OMP_NUM_THREADS=4 ./census
// Without OpenMP the computation is serial. Uses GCC/Clang unsigned __int128.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using U64 = std::uint64_t;
using U32 = std::uint32_t;
using U128 = unsigned __int128;
using Rows = std::array<U64, 12>;

struct Counts {
    Rows triangles{}, exceptions{};
    U64 sums = 0, hits = 0;
};

int main() {
    // Loop over coprime a+b=c, a<b. The ordering with 3 not dividing m
    // has m=c-2a and n=a. Its height is c^2-a^2 > 3c^2/4.
    constexpr U32 last = 200000;
    Rows power{};
    power[0] = 1;
    for (U32 j = 1; j <= 11; ++j) power[j] = 10*power[j-1];

    // Every argument of rad below is at most 2*last.
    std::vector<U32> rad(2*last+1, 1), prime(last+1);
    for (U32 p = 2; p <= 2*last; ++p) {
        if (rad[p] != 1) continue;
        for (U32 i = p; i <= 2*last; i += p) {
            rad[i] *= p;
            if (i <= last) prime[i] = p;
        }
    }

    std::vector<Counts> row(last+1);
    #ifdef _OPENMP
    #pragma omp parallel
    #endif
    {
        std::vector<U32> excluded(last/2+1);
        #ifdef _OPENMP
        #pragma omp for schedule(dynamic,64)
        #endif
        for (U32 c = 3; c <= last; ++c) {
            const U64 cc = U64(c)*c;
            const U32 bound = (c-1)/2;
            for (U32 t = c; t > 1;) {
                const U32 p = prime[t];
                for (U32 a = p; a <= bound; a += p) excluded[a] = c;
                do { t /= p; } while (t%p == 0);
            }
            U32 j = 1;
            while (cc > power[j]) ++j;
            Counts &r = row[c];
            for (U32 a = 1; a <= bound; ++a) {
                if (excluded[a] == c) continue;
                const U64 first = U64(rad[a])*rad[c-a]*rad[c];
                r.sums += first < cc;
                r.hits += first < c;
                if (3*cc >= 4*power[10] || (c-2*a)%3 == 0) continue;
                const U64 W = cc-U64(a)*a;
                if (W > power[10]) continue;
                // The two products fit into 64 bits. Their product needs 128.
                const U64 second = U64(rad[c-2*a])*rad[c+a]*rad[2*c-a];
                const bool miss = U128(first)*second < 2*U128(W)*W;
                // Since 3c^2/4 < W <= c^2, only two bins are possible.
                const U32 bin = j - (W <= power[j-1] ? 1U : 0U);
                ++r.triangles[bin];
                r.exceptions[bin] += miss;
            }
        }
    }

    Counts total;
    Rows sums{}, hits{};
    for (U32 c = 3; c <= last; ++c) {
        for (U32 j = 1; j <= 10; ++j) {
            total.triangles[j] += row[c].triangles[j];
            total.exceptions[j] += row[c].exceptions[j];
            if (U64(c)*c <= power[j]) hits[j] += row[c].hits;
            if (U64(c)*c <= 4*power[j]) sums[j] += row[c].sums;
        }
    }
    std::cout << "X triangles N1(floor(sqrt(X))) E2(X) N2(floor(2*sqrt(X)))\n";
    for (U32 j = 1; j <= 10; ++j) {
        total.triangles[j] += total.triangles[j-1];
        total.exceptions[j] += total.exceptions[j-1];
        std::cout << power[j] << ' ' << total.triangles[j] << ' '
                  << hits[j] << ' ' << total.exceptions[j] << ' ' << sums[j] << '\n';
    }
    return 0;
}
