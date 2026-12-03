// Exact exhaustive check for the shortest word forcing 7 in division by 101.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <vector>

using Mask = unsigned __int128;
using Count = std::uint64_t;
constexpr int divisor = 101;
constexpr Mask full = (Mask{1} << divisor) - 1;
constexpr int group_bits = 16;
constexpr int group_count = 6;
constexpr int signatures = 1 << group_bits;
using ByteMap = std::array<std::array<Mask, 256>, 13>;

int population(Mask mask) {
    return __builtin_popcountll(static_cast<Count>(mask))
         + __builtin_popcountll(static_cast<Count>(mask >> 64));
}

struct Division {
    Mask killed[4][divisor][10]{};

    Division() {
        int power = 1;
        for (int t = 0; t < 4; ++t) {
            for (int p = 0; p < divisor; ++p) {
                for (int k = 0; k < divisor; ++k) {
                    int remainder = (power * k + p) % divisor;
                    for (int e = 0; e < 10; ++e) {
                        if ((10 * remainder + e) / divisor == 7)
                            killed[t][p][e] |= Mask{1} << k;
                    }
                }
            }
            power = 10 * power % divisor;
        }
        if (power != 1) throw std::logic_error("expected period four");
    }

    template<class Visit>
    void walk(int length, bool end_in_seven, Visit& visit, int t = 0,
              int p = 0, Mask survivors = full) const {
        if (t == length) {
            visit(p, survivors);
            return;
        }
        bool fixed_digit = end_in_seven && t + 1 == length;
        for (int e = fixed_digit ? 7 : 0; e <= (fixed_digit ? 7 : 9); ++e) {
            walk(length, end_in_seven, visit, t + 1, (10*p + e) % divisor,
                 survivors & ~killed[t % 4][p][e]);
        }
    }
};

// Spread nearby remainders among the six index groups. This permutation
// affects running time only. Both sides of the join use the same permutation.
ByteMap relabelling() {
    std::array<int, divisor> position{};
    std::iota(position.begin(), position.end(), 0);
    std::mt19937 engine(108);
    std::shuffle(position.begin(), position.end(), engine);
    ByteMap table{};
    for (int byte = 0; byte < 13; ++byte) {
        for (int value = 1; value < 256; ++value) {
            int k = 8 * byte + __builtin_ctz(static_cast<unsigned>(value));
            table[byte][value] = table[byte][value & (value - 1)];
            if (k < divisor) table[byte][value] |= Mask{1} << position[k];
        }
    }
    return table;
}

Mask relabel(Mask mask, const ByteMap& table) {
    Mask result = 0;
    for (const auto& row : table) {
        result |= row[static_cast<std::uint8_t>(mask)];
        mask >>= 8;
    }
    return result;
}

int signature(Mask mask, int g) {
    return static_cast<int>(mask >> (group_bits * g)) & (signatures - 1);
}

struct Group {
    std::vector<Mask> sorted;
    std::vector<unsigned> offsets, counts;

    void build(const std::vector<Mask>& masks, int g) {
        offsets.assign(signatures + 1, 0);
        counts.assign(signatures, 0);
        for (Mask mask : masks) ++counts[signature(mask, g)];
        std::partial_sum(counts.begin(), counts.end(), offsets.begin() + 1);
        auto next = offsets;
        sorted.resize(masks.size());
        for (Mask mask : masks) sorted[next[signature(mask, g)]++] = mask;

        // counts[key] becomes the number of masks with signature contained in key.
        for (int bit = 1; bit < signatures; bit <<= 1)
            for (int key = 0; key < signatures; ++key)
                if (key & bit) counts[key] += counts[key ^ bit];
    }
};

void exclude_fifteen() {
    const Division division;
    const auto labels = relabelling();
    std::vector<Mask> suffixes;
    int max_killed = 0;
    auto collect = [&](int, Mask survivors) {
        suffixes.push_back(relabel(survivors, labels));
        max_killed = std::max(max_killed, divisor - population(survivors));
    };
    division.walk(7, true, collect);
    std::sort(suffixes.begin(), suffixes.end());
    suffixes.erase(std::unique(suffixes.begin(), suffixes.end()), suffixes.end());
    std::array<Group, group_count> groups;
    for (int g = 0; g < group_count; ++g) groups[g].build(suffixes, g);
    std::cout << "distinct suffix masks=" << suffixes.size()
              << ", maximum suffix kills=" << max_killed << std::endl;

    Count prefixes = 0, retained = 0, comparisons = 0;
    auto join = [&](int p, Mask survivors) {
        ++prefixes;
        if (population(survivors) > max_killed) return;
        ++retained;
        // After eight digits the current remainder is (k+p) mod 101.
        Mask rotated = ((survivors << p) & full) | (survivors >> (divisor - p));
        Mask current = relabel(rotated, labels);
        unsigned best_cost = static_cast<unsigned>(suffixes.size()) + 1;
        int selected = 0, allowed = 0;
        for (int g = 0; g < group_count; ++g) {
            int key = signature(~current, g);
            unsigned cost = groups[g].counts[key];
            if (cost < best_cost) {
                best_cost = cost;
                selected = g;
                allowed = key;
            }
        }
        if (best_cost == 0) return;
        const auto& group = groups[selected];
        for (int set = allowed; ; set = (set - 1) & allowed) {
            unsigned first = group.offsets[set], end = group.offsets[set+1];
            comparisons += end - first;
            for (unsigned i = first; i < end; ++i)
                if ((group.sorted[i] & current) == 0)
                    throw std::logic_error("a fifteen-digit word forced 7");
            if (set == 0) break;
        }
    };
    division.walk(8, false, join);
    if (prefixes != 100000000 || suffixes.size() != 834238 ||
        max_killed != 62 || retained != 99948010)
        throw std::logic_error("unexpected exhaustive counts");
    std::cout << "eight-digit prefixes=" << prefixes << ", retained=" << retained
              << ", full-mask comparisons=" << comparisons
              << ", disjoint pairs=0\n";
}

void check_gap() {
    using Integer = std::int64_t;
    constexpr Integer scale = 10000000000000000LL;
    constexpr Integer word = 3972611679627582LL;
    Integer left = 0, right = scale;
    std::array<int, 16> histogram{};
    for (int k = 0; k < divisor; ++k) {
        Integer quotient = (k*scale + word) / divisor;
        Integer place = scale / 10;
        int position = 0;
        while (place > 0 && quotient / place % 10 != 7) {
            place /= 10;
            ++position;
        }
        if (place == 0) throw std::logic_error("a witness row avoided 7");
        ++histogram[position];
        Integer low = divisor * ((quotient / place) * place) - k*scale;
        Integer high = low + divisor*place;
        if (k == 97 && (position != 15 || low != 3972611679627507LL ||
                        high != 3972611679627608LL))
            throw std::logic_error("unexpected endpoints of row 97");
        left = std::max(left, low);
        right = std::min(right, high);
    }
    if (left != 3972611679627507LL || right != 3972611679627608LL)
        throw std::logic_error("unexpected inverse-branch intersection");
    std::cout << "forcing word=" << word << ", first-7 counts by position:";
    for (int total : histogram) std::cout << ' ' << total;
    std::cout << "\ngap=(" << left << ',' << right << ")/" << scale
              << ", width=" << right-left << '/' << scale << std::endl;
}

int main() {
    check_gap();
    exclude_fifteen();
}
