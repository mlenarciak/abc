// Search exactly for the squarefree kernel of a positive odd integer in a bounded interval.
// The accompanying Python driver supplies Q in decimal and checks the controls and the result.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;
constexpr u64 A = 8ULL * 3 * 11 * 17 * 19 * 29 * 31 * 47 * 53;
constexpr u64 B = 5ULL * 7 * 13 * 23 * 37 * 41 * 43;
constexpr u128 period = u128(A) * B;
static_assert(std::gcd(A, B) == 1 && B <= UINT32_MAX);
constexpr std::array<unsigned, 8> left_primes = {3, 11, 17, 19, 29, 31, 47, 53};
constexpr std::array<unsigned, 7> right_primes = {5, 7, 13, 23, 37, 41, 43};
constexpr std::array<unsigned, 12> mask_primes = {59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107};
constexpr unsigned last_prime = 349;
constexpr std::size_t tile_size = 64;
using MaskTables = std::array<std::vector<u64>, mask_primes.size()>;

struct Conditions {
    unsigned modulo_eight = 0;
    bool allowed[last_prime + 1][last_prime + 1] = {};
    std::vector<unsigned> tail_primes;
};
struct Counts {
    u64 crt = 0, through89 = 0, through107 = 0, through349 = 0, divisors = 0;
};

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

u64 decimal_mod(const std::string& decimal, u64 modulus) {
    u64 remainder = 0;
    for (char digit : decimal) {
        require(digit >= '0' && digit <= '9', "invalid decimal input");
        remainder = (u128(remainder) * 10 + (digit - '0')) % modulus;
    }
    return remainder;
}

Conditions make_conditions(const std::string& q) {
    Conditions tests;
    tests.modulo_eight = decimal_mod(q, 8);
    require(tests.modulo_eight % 2 == 1, "the input must be odd");
    for (unsigned prime = 3; prime <= last_prime; prime += 2) {
        bool composite = false;
        for (unsigned d = 3; d*d <= prime; d += 2) {
            if (prime % d == 0) { composite = true; break; }
        }
        if (composite) continue;
        const unsigned value = decimal_mod(q, prime);
        require(value != 0, "a test prime divides the input");
        for (unsigned s = 1; s < prime; ++s) tests.allowed[prime][value*s*s % prime] = true;
        if (prime > 109) tests.tail_primes.push_back(prime);
    }
    return tests;
}

// A multiple of the other component modulus must lie in Q times the local squares.
// Extending in increasing order of offset preserves sorted order at every prime.
template<class Word, std::size_t N>
std::vector<Word> components(const Conditions& tests, u64 other,
                             const std::array<unsigned, N>& primes, bool include_eight) {
    u64 modulus = include_eight ? 8 : 1;
    const unsigned initial = include_eight ? tests.modulo_eight * (other % 8) % 8 : 0;
    std::vector<Word> rows(1, initial);
    for (unsigned prime : primes) {
        std::vector<Word> next;
        next.reserve(rows.size() * ((prime - 1) / 2));
        std::vector<unsigned char> allowed(2 * prime), residues(rows.size());
        for (unsigned r = 0; r < 2*prime; ++r) allowed[r] = tests.allowed[prime][(other % prime)*r % prime];
        for (std::size_t i = 0; i < rows.size(); ++i) residues[i] = rows[i] % prime;
        for (unsigned k = 0; k < prime; ++k) {
            const u64 offset = k * modulus;
            const unsigned shift = offset % prime;
            for (std::size_t i = 0; i < rows.size(); ++i) {
                if (allowed[residues[i] + shift]) next.push_back(static_cast<Word>(offset + rows[i]));
            }
        }
        require(next.size() == rows.size() * ((prime - 1) / 2), "incomplete component table");
        rows.swap(next);
        modulus *= prime;
    }
    require(modulus == (include_eight ? A : B), "incorrect component modulus");
    return rows;
}

// A word has one bit per y. For a fixed left shift s, bit j records whether Ay_j+s
// passes the character at this prime. Consecutive words are grouped for a sequential scan.
MaskTables make_masks(const Conditions& tests, const std::vector<std::uint32_t>& ys) {
    MaskTables table;
    const std::size_t words = (ys.size() + 63) / 64;
    const std::size_t tiles = (words + tile_size - 1) / tile_size;
    for (std::size_t i = 0; i < mask_primes.size(); ++i) {
        const unsigned prime = mask_primes[i];
        std::vector<std::vector<unsigned char>> shifts(prime);
        for (unsigned v = 0; v < prime; ++v) {
            for (unsigned s = 0; s < prime; ++s) {
                if (tests.allowed[prime][(v+s) % prime]) shifts[v].push_back(s);
            }
        }
        std::vector<u64> source(words * prime, 0);
        for (std::size_t j = 0; j < ys.size(); ++j) {
            const unsigned v = (A % prime) * (ys[j] % prime) % prime;
            const u64 bit = u64(1) << (j % 64);
            u64* row = source.data() + (j / 64) * prime;
            for (unsigned s : shifts[v]) row[s] |= bit;
        }
        table[i].assign(tiles * prime * tile_size, 0);
        for (std::size_t tile = 0; tile < tiles; ++tile) {
            for (unsigned s = 0; s < prime; ++s) {
                u64* out = table[i].data() + (tile*prime + s)*tile_size;
                for (std::size_t k = 0; k < tile_size && tile*tile_size + k < words; ++k)
                    out[k] = source[(tile*tile_size + k)*prime + s];
            }
        }
    }
    return table;
}

template<unsigned Prime>
unsigned left_shift(u64 x, unsigned wrap) {
    return ((B % Prime)*x + Prime - wrap*static_cast<u64>(period % Prime)) % Prime;
}

void test_remaining(u64 candidate, const std::string& q, const Conditions& tests, Counts& counts) {
    ++counts.through107;
    if (!tests.allowed[109][candidate % 109]) return;
    for (unsigned prime : tests.tail_primes) {
        if (!tests.allowed[prime][candidate % prime]) return;
    }
    ++counts.through349;
    if (decimal_mod(q, candidate) == 0) {
        std::cout << "divisor " << candidate << '\n';
        ++counts.divisors;
    }
}

// Every candidate is uniquely Bx+Ay-wrap*AB. For decreasing x the admissible y-range
// moves forward. The half-open indices [begin,end) include both numerical endpoints.
Counts search(u64 low, u64 high, const std::string& q, const Conditions& tests,
              const std::vector<u64>& xs, const std::vector<std::uint32_t>& ys,
              const MaskTables& tables) {
    Counts counts;
    for (unsigned wrap = 0; wrap <= 1; ++wrap) {
        const u128 offset = wrap * period, left = offset + low, right = offset + high;
        std::size_t index = xs.size(), begin = 0, end = 0;
        if (wrap == 0)
            index = std::upper_bound(xs.begin(), xs.end(), static_cast<u64>(right / B)) - xs.begin();
        while (index != 0) {
            const u64 x = xs[--index];
            const u128 bx = u128(B) * x;
            while (begin < ys.size() && bx + u128(A)*ys[begin] < left) ++begin;
            if (begin == ys.size()) break;
            end = std::max(end, begin);
            while (end < ys.size() && bx + u128(A)*ys[end] <= right) ++end;
            if (begin == end) continue;
            counts.crt += end - begin;
            const std::array<unsigned, 12> shift = {
                left_shift<59>(x,wrap), left_shift<61>(x,wrap), left_shift<67>(x,wrap), left_shift<71>(x,wrap),
                left_shift<73>(x,wrap), left_shift<79>(x,wrap), left_shift<83>(x,wrap), left_shift<89>(x,wrap),
                left_shift<97>(x,wrap), left_shift<101>(x,wrap), left_shift<103>(x,wrap), left_shift<107>(x,wrap)};
            const std::size_t first = begin / 64, last = (end - 1) / 64;
            for (std::size_t tile = first / tile_size; tile <= last / tile_size; ++tile) {
                std::array<const u64*, 12> mask;
                for (std::size_t j = 0; j < mask.size(); ++j)
                    mask[j] = tables[j].data() + (tile*mask_primes[j] + shift[j])*tile_size;
                const std::size_t from = tile == first / tile_size ? first % tile_size : 0;
                const std::size_t past = tile == last / tile_size ? last % tile_size + 1 : tile_size;
                alignas(64) u64 base[tile_size], final[tile_size];
                for (std::size_t k = from; k < past; ++k) {
                    base[k] = mask[0][k] & mask[1][k] & mask[2][k] & mask[3][k]
                            & mask[4][k] & mask[5][k] & mask[6][k] & mask[7][k];
                    final[k] = base[k] & mask[8][k] & mask[9][k] & mask[10][k] & mask[11][k];
                }
                if (tile == first / tile_size) {
                    const u64 keep = ~u64(0) << (begin % 64);
                    base[from] &= keep;
                    final[from] &= keep;
                }
                if (tile == last / tile_size) {
                    const u64 keep = ~u64(0) >> (63 - (end - 1) % 64);
                    base[past - 1] &= keep;
                    final[past - 1] &= keep;
                }
                for (std::size_t k = from; k < past; ++k) {
                    counts.through89 += __builtin_popcountll(base[k]);
                    u64 bits = final[k];
                    while (bits != 0) {
                        const unsigned bit = __builtin_ctzll(bits);
                        bits &= bits - 1;
                        const std::size_t pos = 64*(tile*tile_size + k) + bit;
                        const u64 d = static_cast<u64>(bx + u128(A)*ys[pos] - offset);
                        require(d >= low && d <= high, "candidate outside requested interval");
                        test_remaining(d, q, tests, counts);
                    }
                }
            }
        }
    }
    return counts;
}

int main(int argc, char** argv) {
    try {
        require(argc == 4, "usage: verifier lower upper decimal_Q");
        const u64 low = std::stoull(argv[1]), high = std::stoull(argv[2]);
        require(low > 0 && low <= high && high < period, "invalid search interval");
        const std::string q = argv[3];
        const auto tests = make_conditions(q);
        const auto xs = components<u64>(tests, B, left_primes, true);
        const auto ys = components<std::uint32_t>(tests, A, right_primes, false);
        require(xs.size() == 45208800 && ys.size() == 2993760, "incorrect CRT list sizes");
        const auto tables = make_masks(tests, ys);
        const auto counts = search(low, high, q, tests, xs, ys, tables);
        std::cout << "counts " << low << ' ' << high << ' ' << counts.crt << ' ' << counts.through89
                  << ' ' << counts.through107 << ' ' << counts.through349 << ' ' << counts.divisors << '\n';
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
