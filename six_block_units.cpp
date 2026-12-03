// Exhaust the units-column alternatives in six-block-coverage.md.
// Build with c++ -std=c++17 -O2 six_block_units.cpp -o /tmp/six-block-units
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>

struct Row {
    int sign;
    int offset;
    int choices;

    int value(int t, int branch) const {
        // The added 100 makes the quotient ordinary floor division.
        // It does not change either the last digit or differences of high parts.
        return 100 + sign * t + offset - sign * branch;
    }
};

using Rows = std::array<Row, 6>;

int high_expression_count(const Rows& rows, int left, int right) {
    int count = 0;
    for (const Row& row : rows) {
        int lo = 100, hi = 0;
        for (int s = left; s <= right; ++s) {
            for (int branch = 0; branch < row.choices; ++branch) {
                const int quotient = row.value(s, branch) / 10;
                lo = std::min(lo, quotient);
                hi = std::max(hi, quotient);
            }
        }
        count += 1 + hi - lo;
    }
    return count;
}

bool has_adjacent_choice(const Rows& rows, const std::array<int, 10>& mask, int s) {
    const int risks = mask[s] | mask[s+1];
    if (risks == 0 || (risks & (risks-1)) != 0) return false;
    int row_number = 0;
    while ((risks & (1 << row_number)) == 0) ++row_number;
    const Row& row = rows[row_number];
    if (row.choices != 2) return false;
    for (int branch = 0; branch < 2; ++branch) {
        if (row.value(s, branch) % 10 == 7 &&
            row.value(s+1, branch) % 10 == 7) return false;
    }
    return high_expression_count(rows, s, s+1) <= 8;
}

int main() {
    int singles = 0, pairs = 0;
    for (int configuration = 0; configuration < 1000000; ++configuration) {
        Rows rows;
        std::array<int, 10> mask{};
        int code = configuration;
        for (int i = 0; i < 6; ++i) {
            rows[i] = {i % 2 == 0 ? -1 : 1, code % 10, i == 0 ? 1 : 2};
            code /= 10;
            for (int s = 0; s < 10; ++s)
                for (int branch = 0; branch < rows[i].choices; ++branch)
                    if (rows[i].value(s, branch) % 10 == 7) mask[s] |= 1 << i;
        }
        bool single = false;
        for (int s = 0; s < 10; ++s)
            if (mask[s] == 0 && high_expression_count(rows, s, s) <= 8) single = true;
        if (single) {
            ++singles;
            continue;
        }
        bool pair = false;
        for (int s = 0; s < 9; ++s)
            if (has_adjacent_choice(rows, mask, s)) pair = true;
        if (!pair) {
            std::cerr << "uncovered configuration " << configuration << '\n';
            return EXIT_FAILURE;
        }
        ++pairs;
    }
    std::cout << singles << " single-unit cases, " << pairs << " adjacent-unit cases\n";
    return singles == 992800 && pairs == 7200 ? EXIT_SUCCESS : EXIT_FAILURE;
}
