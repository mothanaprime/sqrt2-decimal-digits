// Finite three-decimal-column calculation for carry-chain-eight-blocks.md.
// Compile without -DNDEBUG: the assertions also check the raw mask ordering.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <tuple>
#include <vector>

namespace {
constexpr int rows = 8;
constexpr int full = (1 << rows) - 1;

int bit_count(int mask) {
    return __builtin_popcount(static_cast<unsigned>(mask));
}

// Each arc starts at a marked point. Its two counts describe the rows crossed
// on the way to the next point in increasing circular order.
struct Arc {
    int source;
    int avoid_seven;
    int avoid_two;

    bool operator<(const Arc& other) const {
        return std::tie(avoid_seven, avoid_two, source) <
               std::tie(other.avoid_seven, other.avoid_two, other.source);
    }
};
using Profile = std::vector<Arc>;
using Profiles = std::set<Profile>;

Profile canonical(const Profile& ring) {
    Profile best;
    for (std::size_t first = 0; first < ring.size(); ++first) {
        for (int swap_sources : {0, 1}) {
            Profile rotated;
            for (std::size_t j = 0; j < ring.size(); ++j) {
                Arc arc = ring[(first + j) % ring.size()];
                arc.source ^= swap_sources;
                rotated.push_back(arc);
            }
            if (best.empty() || rotated < best) best = rotated;
        }
    }
    return best;
}

class OneColumn {
public:
    explicit OneColumn(const Profile& ring) : ring_(ring) {
        struct Group { int arc, forbidden, size; };
        std::vector<Group> groups;
        for (int i = 0; i < static_cast<int>(ring.size()); ++i) {
            if (ring[i].avoid_seven) groups.push_back({i, 7, ring[i].avoid_seven});
            if (ring[i].avoid_two) groups.push_back({i, 2, ring[i].avoid_two});
        }
        // Anchor an offset of the largest interchangeable group at zero.
        std::stable_sort(groups.begin(), groups.end(), [](Group a, Group b) {
            return a.size > b.size;
        });
        int row = 0;
        for (Group group : groups) {
            for (int j = 0; j < group.size; ++j, ++row) {
                forbidden_[row] = group.forbidden;
                start_group_[row] = (j == 0);
                if (group.forbidden == 7) seven_mask_ |= 1 << row;
                for (int i = group.arc + 1; i < static_cast<int>(ring.size()); ++i)
                    states_[i] |= 1 << row;
            }
        }
        assert(row == rows && bit_count(seven_mask_) == 4);
    }

    void enumerate() { assign(0); }
    Profiles successors;
    std::uint64_t assignments = 0;

private:
    void assign(int i) {
        if (i == rows) {
            visit();
            return;
        }
        const int least = start_group_[i] ? 0 : offsets_[i - 1];
        const int greatest = i == 0 ? 0 : 9;
        for (int a = least; a <= greatest; ++a) {
            offsets_[i] = a;
            assign(i + 1);
        }
    }

    void visit() {
        ++assignments;
        std::array<int, 10> banned_at_zero{}, banned_at_one{}, wrap{}, extra{};
        for (int i = 0; i < rows; ++i) {
            const int a = offsets_[i];
            const int banned = (10 + forbidden_[i] - a) % 10;
            banned_at_zero[banned] |= 1 << i;
            banned_at_one[(banned + 9) % 10] |= 1 << i;
            for (int t = 10 - a; t < 10; ++t) wrap[t] |= 1 << i;
            extra[9 - a] |= 1 << i;
        }

        std::array<int, rows + 1> masks{}, sources{};
        int size = 0, last_raw = 0;
        for (int t = 0; t < 10; ++t) {
            for (std::size_t j = 0; j < ring_.size(); ++j) {
                const int state = states_[j];
                if ((banned_at_zero[t] & ~state) || (banned_at_one[t] & state)) continue;
                const int raw = wrap[t] | (extra[t] & state);
                assert((last_raw & ~raw) == 0);  // actual inclusion, before quotienting
                last_raw = raw;
                const int source = ring_[j].source;
                // Only the all-zero and all-one masks differ by a constant
                // vector. Arbitrary complementary masks remain distinct.
                if (size && raw == full && masks[0] == 0) {
                    if (sources[0] != source) return;
                    continue;
                }
                if (size && raw == masks[size - 1]) {
                    if (sources[size - 1] != source) return;
                    continue;
                }
                assert(size < rows + 1);
                masks[size] = raw;
                sources[size++] = source;
            }
        }
        assert(size >= 2 && size <= rows);
        Profile next;
        int sevens = 0, twos = 0;
        for (int i = 0; i < size; ++i) {
            int from = masks[i], to = masks[(i + 1) % size];
            const int crossed = (from & ~to) ? ((~from | to) & full) : (to & ~from);
            const int p = bit_count(crossed & seven_mask_);
            const int m = bit_count(crossed & (full ^ seven_mask_));
            assert(p + m > 0);
            sevens += p;
            twos += m;
            next.push_back({sources[i], p, m});
        }
        assert(sevens == 4 && twos == 4);
        successors.insert(canonical(next));
    }

    const Profile& ring_;
    std::array<int, rows> forbidden_{}, offsets_{}, states_{};
    std::array<bool, rows> start_group_{};
    int seven_mask_ = 0;
};

Profiles minimal_profiles(const Profiles& profiles) {
    std::vector<Profile> ordered(profiles.begin(), profiles.end());
    std::stable_sort(ordered.begin(), ordered.end(), [](const Profile& a, const Profile& b) {
        return a.size() < b.size();
    });
    Profiles kept;
    for (const Profile& ring : ordered) {
        bool dominated = false;
        const int size = static_cast<int>(ring.size());
        for (int keep = 1; keep < (1 << size) && !dominated; ++keep) {
            Profile sub;
            int colors = 0;
            for (int i = 0; i < size; ++i) {
                if (!(keep & (1 << i))) continue;
                colors |= 1 << ring[i].source;
                Arc arc{ring[i].source, 0, 0};
                int j = i;
                do {
                    arc.avoid_seven += ring[j].avoid_seven;
                    arc.avoid_two += ring[j].avoid_two;
                    j = (j + 1) % size;
                } while (!(keep & (1 << j)));
                sub.push_back(arc);
            }
            if (colors == 3 && kept.count(canonical(sub))) dominated = true;
        }
        if (!dominated) kept.insert(ring);
    }
    return kept;
}

// A separate check with ordinary decimal addition, before any circular
// normalization. All low carry vectors and all free final digits are tried.
std::set<int> ordinary_successors(const std::set<int>& starts, const std::string& output) {
    std::set<int> ends;
    for (int low : starts) for (int last = 0; last < 10; ++last) {
        if (last == 7) continue;
        int x = last, high = 0;
        bool legal = true;
        for (int i = 6; i >= 0; --i) {
            int difference = output[i] - '0' - ((low >> i) & 1) - x;
            if (difference < 0) {
                difference += 10;
                high |= 1 << i;
            }
            x = difference;
            if (x == 7) {
                legal = false;
                break;
            }
        }
        if (legal) ends.insert(high);
    }
    return ends;
}

void check_original_coordinates() {
    auto first = ordinary_successors({0}, "9231381");
    auto second = ordinary_successors({31}, "9231381");
    assert(ordinary_successors(first, "6019013") == std::set<int>({7, 19, 54, 112}));
    assert(ordinary_successors(second, "6019013") == std::set<int>({31, 55, 115, 118}));
    for (const std::string output : {"0000000", "9999999", "7167369", "8682102", "7017177"}) {
        for (int low = 0; low < 128; ++low) for (int t = 0; t < 10; ++t) {
            int signed_sum = 0, x = t, next_h = 0;
            bool ordinary_safe = t != 7, transformed_safe = t != 7;
            for (int i = 6; i >= 0; --i) {
                const int e = output[i] - '0', incoming = (low >> i) & 1;
                int difference = e - incoming - x;
                const int carry = difference < 0;
                x = difference + 10 * carry;
                ordinary_safe &= x != 7;
                const int sign = (i % 2) ? 1 : -1;
                signed_sum += sign * (e - incoming - 9);
                const int raw = t + signed_sum;
                const int z = (raw % 10 + 10) % 10;
                const int h = (raw - z) / 10;
                assert(z == (sign == 1 ? x : 9 - x));
                assert(carry == -sign * (h - next_h));
                next_h = h;
                transformed_safe &= z != (sign == 1 ? 7 : 2);
            }
            assert(ordinary_safe == transformed_safe);
        }
    }
}
}  // namespace

int main(int argc, char** argv) {
    if (argc > 2 || (argc == 2 && std::string(argv[1]) != "--unpruned")) return 2;
    const bool prune = argc == 1;
    check_original_coordinates();
    Profiles frontier;
    for (int p = 0; p <= 4; ++p) for (int m = 0; m <= 4; ++m) {
        if (p + m > 0 && p + m < rows)
            frontier.insert(canonical({{0,p,m}, {1,4-p,4-m}}));
    }
    std::cout << "columns  starts  assignments  edges  successors  retained\n";
    for (int col = 1; col <= 3; ++col) {
        Profiles next;
        std::uint64_t assignments = 0, edges = 0;
        for (const Profile& ring : frontier) {
            if (col == 3) {
                assert(ring.size() == rows);
                for (int i = 0; i < rows; ++i) {
                    assert(ring[i].avoid_seven + ring[i].avoid_two == 1);
                    assert(ring[i].source != ring[(i + 1) % rows].source);
                }
            }
            OneColumn check(ring);
            check.enumerate();
            assignments += check.assignments;
            edges += check.successors.size();
            next.insert(check.successors.begin(), check.successors.end());
        }
        auto retained = prune ? minimal_profiles(next) : next;
        std::cout << col << " " << frontier.size() << " " << assignments << " "
                  << edges << " " << next.size() << " " << retained.size() << std::endl;
        frontier = std::move(retained);
    }
    return frontier.empty() ? 0 : 1;
}
