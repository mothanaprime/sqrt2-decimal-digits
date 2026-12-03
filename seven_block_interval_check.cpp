// Compile: c++ -O2 -std=c++17 seven_block_interval_check.cpp -o /tmp/seven-check
// Run: /tmp/seven-check
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int full_mask = 1023;
struct Interval {
    int left, right, mask;
};
struct Row {
    std::array<int, 2> allowed{};
    std::vector<int> output_width;
};

int mod10(int n) { return (n % 10 + 10) % 10; }
int floor10(int n) { return (n - mod10(n)) / 10; }

std::vector<Interval> make_intervals() {
    std::vector<Interval> result;
    for (int length = 1; length <= 10; ++length) {
        for (int left = 0; left + length <= 10; ++left) {
            result.push_back({left, left + length - 1, ((1 << length) - 1) << left});
        }
    }
    return result;
}

// The four types are fixed positive, fixed negative, uncertain positive,
// uncertain negative. An uncertain offset takes either b or b+1.
std::array<Row, 40> make_rows(const std::vector<Interval>& intervals) {
    std::array<Row, 40> rows;
    for (int type = 0; type < 4; ++type) {
        const int sign = type % 2 == 0 ? 1 : -1;
        const int width = type / 2;
        for (int b = 0; b < 10; ++b) {
            Row& row = rows[10 * type + b];
            for (int u = 0; u <= 1; ++u) {
                for (int v = 0; v < 10; ++v) {
                    if (mod10(b + sign * v + u * width) != 7)
                        row.allowed[u] |= 1 << v;
                }
            }
            for (const Interval& interval : intervals) {
                int first = b + sign * interval.left;
                int last = b + sign * interval.right;
                row.output_width.push_back(floor10(std::max(first, last) + width)
                                           - floor10(std::min(first, last)));
            }
        }
    }
    return rows;
}

class Checker {
    const std::vector<Interval> intervals = make_intervals();
    const std::array<Row, 40> rows = make_rows(intervals);
    std::vector<int> types, selected;
    int max_output = 0;
    long long tested = 0, failed = 0;

    bool within_width(int interval_index) const {
        int total = 0;
        for (int r : selected) total += rows[r].output_width[interval_index];
        return total <= max_output;
    }

    bool has_interval() const {
        int common = full_mask;
        for (int r : selected) common &= rows[r].allowed[0] & rows[r].allowed[1];
        for (int v = 0; v < 10; ++v) {
            if ((common & (1 << v)) && within_width(v)) return true;
        }
        std::array<int, 256> possibilities{full_mask};
        int count = 1;
        for (int r : selected) {
            const auto& allowed = rows[r].allowed;
            if (allowed[0] == allowed[1]) {
                for (int j = 0; j < count; ++j) possibilities[j] &= allowed[0];
            } else {
                for (int j = 0; j < count; ++j) {
                    possibilities[count + j] = possibilities[j] & allowed[1];
                    possibilities[j] &= allowed[0];
                }
                count *= 2;
            }
        }
        for (int h = 10; h < static_cast<int>(intervals.size()); ++h) {
            if (!within_width(h)) continue;
            const int mask = intervals[h].mask;
            if (std::all_of(possibilities.begin(), possibilities.begin() + count,
                            [mask](int choices) { return (choices & mask) != 0; }))
                return true;
        }
        return false;
    }

    void enumerate(int j) {
        if (j == static_cast<int>(types.size())) {
            ++tested;
            if (!has_interval()) ++failed;
            return;
        }
        int first = 10 * types[j];
        if (j > 0 && types[j] == types[j-1]) first = selected[j-1];
        for (int r = first; r < 10 * types[j] + 10; ++r) {
            selected[j] = r;
            enumerate(j + 1);
        }
    }

public:
    std::pair<long long, long long> run(int positive, int negative, int flex_positive,
                                       int flex_negative, int cap) {
        types.clear();
        const int groups[] = {positive-flex_positive, negative-flex_negative,
                              flex_positive, flex_negative};
        for (int t = 0; t < 4; ++t) types.insert(types.end(), groups[t], t);
        selected.resize(types.size());
        max_output = cap;
        tested = failed = 0;
        enumerate(0);
        return {tested, failed};
    }
};
} // namespace

int main() {
    Checker checker;
    for (const auto [start, cap] : std::vector<std::pair<int,int>>{{6,3},{3,2},{2,1}}) {
        long long tested = 0, failed = 0;
        for (int pos = 0; pos <= 3; ++pos) {
            int neg = start - pos;
            if (neg < 0 || neg > 4 || (start == 6 && pos != 3)) continue;
            const auto [n, f] = checker.run(3, 4, pos, neg, cap);
            tested += n;
            failed += f;
        }
        std::cout << "seven blocks, " << start << " -> " << cap
                  << ": " << failed << " failures in " << tested << " arrays\n";
        if (failed != 0) return 1;
    }
    const auto [n, f] = checker.run(4, 4, 0, 1, 0);
    std::cout << "eight blocks, one uncertain negative row -> 0: "
              << f << " failures in " << n << " arrays\n";
    return f == 170 && n == 1573000 ? 0 : 1;
}
