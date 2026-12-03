// c++ -O3 -std=c++17 eight_block_pair_check.cpp -o /tmp/eight-pairs
// /tmp/eight-pairs [omitted decimal digit, default 7]
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

using Vector = std::array<int,8>;
using States = std::vector<Vector>;
using Pair = std::pair<States, States>;
using Node = std::pair<int, Pair>;

constexpr Vector zero{};
int sign(int i) { return i < 4 ? 1 : -1; }
int mod10(int v) { return (v % 10 + 10) % 10; }
int floor10(int v) { return (v - mod10(v)) / 10; }

Vector second_origin(int distance, int positive) {
    Vector v{};
    for (int i = 4-positive; i < 4; ++i) v[i] = 1;
    for (int i = 8-(distance-positive); i < 8; ++i) v[i] = -1;
    return v;
}

struct TwoRows {
    std::array<int,2> allowed{};
    int carry[2][10]{};
};

struct Patterns {
    States canonical;
    States labelled;
};

// Enumerate unit offsets up to permutations of rows having the same sign
// and the same initial difference. A bit-mask indexes admissible controls.
class FirstColumn {
    std::array<TwoRows,40> table{};
    Vector kind{}, b{}, key{};
    long long tested = 0;
    int cap = 0;

    bool advances() const {
        int left = 1023, right = 1023;
        for (int row : key) {
            left &= table[row].allowed[0];
            right &= table[row].allowed[1];
        }
        for (int l=left; l; l&=l-1) {
            const int x = __builtin_ctz(static_cast<unsigned>(l));
            for (int r=right; r; r&=r-1) {
                const int y = __builtin_ctz(static_cast<unsigned>(r));
                int h = 0;
                for (int row : key)
                    h += std::abs(table[row].carry[0][x] - table[row].carry[1][y]);
                if (h <= cap) return true;
            }
        }
        return false;
    }

    void enumerate(int i, Patterns& failures) {
        if (i == 8) {
            ++tested;
            if (!advances()) failures.canonical.push_back(b);
            return;
        }
        const int first = i && kind[i] == kind[i-1] ? b[i-1] : 0;
        for (b[i]=first; b[i]<10; ++b[i]) {
            key[i] = 10*kind[i] + b[i];
            enumerate(i+1, failures);
        }
    }

    void relabel(Vector v, int i, States& output) const {
        if (i == 8) {
            output.push_back(v);
            return;
        }
        int end = i+1;
        while (end < 8 && kind[i] == kind[end]) ++end;
        do { relabel(v, end, output); }
        while (std::next_permutation(v.begin()+i, v.begin()+end));
    }

public:
    explicit FirstColumn(int omitted) {
        for (int type=0; type<4; ++type) {
            const int s = type%2 ? -1 : 1;
            const int changed = type/2;
            for (int r=0; r<10; ++r) {
                auto& row = table[10*type+r];
                for (int orientation=0; orientation<2; ++orientation)
                    for (int w=0; w<10; ++w) {
                        const int v = r + s*(w + orientation*changed);
                        if (mod10(v) != omitted) row.allowed[orientation] |= 1<<w;
                        row.carry[orientation][w] = floor10(v);
                    }
            }
        }
    }

    std::pair<long long, Patterns> run(int distance, int positive, int target) {
        const Vector second = second_origin(distance, positive);
        for (int i=0; i<8; ++i)
            kind[i] = (i>=4) + 2*(second[i]!=0);
        tested = 0;
        cap = target;
        Patterns failures;
        enumerate(0, failures);
        for (const auto& v : failures.canonical) relabel(v, 0, failures.labelled);
        return {tested, std::move(failures)};
    }
};

States advance(const Vector& digits, const States& old, int omitted) {
    States output;
    for (const Vector& state : old)
        for (int w=0; w<10; ++w) {
            Vector next;
            int i = 0;
            for (; i<8; ++i) {
                const int v = digits[i] + state[i] + sign(i)*w;
                if (mod10(v) == omitted) break;
                next[i] = floor10(v);
            }
            if (i==8 && std::find(output.begin(), output.end(), next)==output.end())
                output.push_back(next);
        }
    return output;
}

struct Closest {
    int distance = 1000;
    Vector x{}, y{};
};

Closest closest(const Pair& pair, int stop_below) {
    Closest result;
    for (const Vector& x : pair.first)
        for (const Vector& y : pair.second) {
            int h = 0;
            for (int i=0; i<8; ++i) h += std::abs(x[i]-y[i]);
            if (h < result.distance) result = {h,x,y};
            if (h < stop_below) return result;
        }
    return result;
}

// Rebase at one closest pair. Future unit digits can absorb the translation.
// The original two sets are preserved, not just the closest representatives.
Node normalize(Pair pair, Vector x, Vector y, int f) {
    int direction = 0;
    for (int i=0; i<8; ++i) {
        const int s = sign(i)*(y[i]-x[i]);
        if (s == 0) continue;
        if (std::abs(s)!=1 || (direction && direction!=s))
            throw std::logic_error("unordered states");
        direction = s;
    }
    if (direction < 0) {
        std::swap(x,y);
        std::swap(pair.first,pair.second);
    }
    Vector permutation{};
    int count = 0, positive = 0;
    for (int start : {0,4})
        for (bool changed : {false,true})
            for (int i=start; i<start+4; ++i)
                if ((x[i]!=y[i]) == changed) {
                    permutation[count++] = i;
                    positive += i<4 && changed;
                }
    for (States* set : {&pair.first,&pair.second}) {
        for (Vector& v : *set) {
            Vector rebased;
            for (int i=0; i<8; ++i) rebased[i] = v[permutation[i]]-x[permutation[i]];
            v = rebased;
        }
        std::sort(set->begin(),set->end());
    }
    if (!std::binary_search(pair.first.begin(),pair.first.end(),zero) ||
        !std::binary_search(pair.second.begin(),pair.second.end(),second_origin(f,positive)))
        throw std::logic_error("lost the reference pair");
    return {positive,std::move(pair)};
}

void check_multiple_columns(FirstColumn& checker, int f, int depth_limit, int omitted) {
    std::vector<Patterns> failures;
    std::set<Node> active;
    for (int p=0; p<=f; ++p) {
        auto [tested, bad] = checker.run(f,p,f-1);
        std::cout << "distance " << f << ", positive changes " << p << ": "
                  << bad.canonical.size() << "/" << tested << " single-column failures; "
                  << bad.labelled.size() << " labelled\n";
        failures.push_back(std::move(bad));
        active.insert({p,{{zero},{second_origin(f,p)}}});
    }
    for (int depth=1; depth<=depth_limit; ++depth) {
        long long tried=0, missed=0;
        std::set<Node> next_nodes;
        for (const auto& [positive, pair] : active) {
            const auto& cases = depth==1 ? failures[positive].canonical : failures[positive].labelled;
            for (const auto& b : cases) {
                ++tried;
                Pair next{advance(b,pair.first,omitted),advance(b,pair.second,omitted)};
                const Closest c = closest(next,f);
                if (c.distance < f) continue;
                if (c.distance != f) throw std::logic_error("distance increased");
                ++missed;
                next_nodes.insert(normalize(std::move(next),c.x,c.y,f));
            }
        }
        std::cout << "distance " << f << ", depth " << depth << ": "
                  << tried << " tested, " << missed << " still separated, "
                  << next_nodes.size() << " distinct states" << std::endl;
        active.swap(next_nodes);
    }
    if (!active.empty()) throw std::logic_error("unresolved pair");
}

int main(int argc, char** argv) {
    if (argc > 2 || (argc == 2 && (argv[1][0] < '0' || argv[1][0] > '9'
                                 || argv[1][1] != '\0'))) {
        std::cerr << "usage: eight-pairs [omitted decimal digit, default 7]\n";
        return 2;
    }
    const int omitted = argc == 2 ? argv[1][0]-'0' : 7;
    std::cout << "omitted decimal digit: " << omitted << std::endl;
    FirstColumn checker(omitted);
    for (int f=3; f<=8; ++f) {
        long long tested = 0;
        for (int p=std::max(0,f-4); p<=std::min(4,f); ++p) {
            auto [n,bad] = checker.run(f,p,2);
            if (!bad.canonical.empty()) throw std::logic_error("one-step reduction failed");
            tested += n;
        }
        std::cout << "distance " << f << " to at most 2: " << tested << " arrays" << std::endl;
    }
    check_multiple_columns(checker, 2, 2, omitted);
    check_multiple_columns(checker, 1, 3, omitted);
}
