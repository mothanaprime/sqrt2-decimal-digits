// Exhaustive search over subsets of {1,...,100} of sizes 1 through 4.
// Input number 7/9. A column costs one if any translated report differs.
// Candidate numbers must avoid 7 forever. Compile with C++17 and -O3.

#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

namespace {
constexpr int denominator = 101;
constexpr int phases = 4;  // 10^2 = -1 mod 101
constexpr int max_rows = 4;
constexpr int max_cells = max_rows + 1;
constexpr int infinity_cost = std::numeric_limits<int>::max() / 4;
using Costs = std::array<int, max_cells>;
using Labels = std::array<int, max_rows>;

// Each fine cell [j/101,(j+1)/101) contains an avoiding terminating
// decimal with at most four digits, except the nine cells inside [.7,.8).
std::array<int, denominator + 1> live_prefix() {
    std::array<bool, denominator> live{};
    for (int n = 0; n < 10000; ++n) {
        if (std::to_string(n).find('7') == std::string::npos)
            live[denominator * n / 10000] = true;
    }
    std::array<int, denominator + 1> prefix{};
    for (int j = 0; j < denominator; ++j) {
        const bool inside_seven = 10*j >= 7*denominator &&
                                  10*(j+1) <= 8*denominator;
        assert(live[j] == !inside_seven);
        prefix[j+1] = prefix[j] + live[j];
    }
    return prefix;
}
const auto live_count = live_prefix();

struct Layer {
    std::array<int, max_cells + 1> cuts{};
    std::array<bool, max_cells> live{};
    // cost[next cell][previous cell], minimized over allowed digits.
    std::array<Costs, max_cells> cost{};
};

std::array<Layer, phases> make_layers(const Labels& labels, int n) {
    std::array<Layer, phases> layers{};
    for (int h = 0, scale = 1; h < phases; ++h, scale *= 10) {
        auto& layer = layers[h];
        for (int k = 0; k < n; ++k)
            layer.cuts[k+1] = denominator - scale*labels[k] % denominator;
        layer.cuts[n+1] = denominator;
        std::sort(layer.cuts.begin(), layer.cuts.begin()+n+2);
        for (int i = 0; i <= n; ++i) {
            layer.live[i] = live_count[layer.cuts[i+1]] > live_count[layer.cuts[i]];
            layer.cost[i].fill(infinity_cost);
        }
    }
    for (int h = 0; h < phases; ++h) {
        auto& layer = layers[h];
        const auto& next = layers[(h+1) % phases];
        for (int j = 0; j <= n; ++j) {
            if (!next.live[j]) continue;
            for (int digit = 0; digit <= 9; ++digit) {
                if (digit == 7) continue;
                // Evaluate at the left endpoint. Carry and report are
                // constant throughout this next cell for each fixed digit.
                int x = denominator*digit + next.cuts[j];
                int i = std::upper_bound(layer.cuts.begin(), layer.cuts.begin()+n+2,
                                         x/10) - layer.cuts.begin() - 1;
                assert(layer.live[i]);
                int mismatch = 0;
                for (int k = 1; k <= n; ++k) {
                    int shift = 10*(denominator - layer.cuts[k]);
                    int observed = (70*denominator + 9*shift)/(9*denominator) % 10;
                    int candidate = (x + shift)/denominator % 10;
                    if ((observed == 7) != (candidate == 7)) {
                        mismatch = 1;
                        break;
                    }
                }
                layer.cost[j][i] = std::min(layer.cost[j][i], mismatch);
            }
        }
    }
    return layers;
}

struct State {
    Costs relative{};
    // A bit marks a cell attaining all prefix minima since the last restart.
    // Zero starts a fresh segment while retaining the conditional costs.
    unsigned compatible = 0;
    bool operator==(const State& other) const {
        return relative == other.relative && compatible == other.compatible;
    }
};

State advance(const State& state, const Layer& layer, const Layer& next, int n) {
    State result;
    int minimum = infinity_cost;
    unsigned possible = 0;
    for (int j = 0; j <= n; ++j) {
        if (!next.live[j]) continue;
        int best = infinity_cost;
        int compatible_best = infinity_cost;
        for (int i = 0; i <= n; ++i) {
            if (layer.cost[j][i] == infinity_cost) continue;
            int cost = state.relative[i] + layer.cost[j][i];
            best = std::min(best, cost);
            if (!state.compatible || (state.compatible & (1u << i)))
                compatible_best = std::min(compatible_best, cost);
        }
        assert(best < infinity_cost);
        result.relative[j] = best;
        minimum = std::min(minimum, best);
        if (compatible_best == best) possible |= 1u << j;
    }
    for (int j = 0; j <= n; ++j) {
        if (!next.live[j]) continue;
        result.relative[j] -= minimum;
        // Changing only the tail changes each translated prefix by at
        // most one modulo 10^N. The trailing 9/0 carry chain is dark on
        // both sides, so at most one 7 indicator changes per observer.
        assert(result.relative[j] <= n);
        if (result.relative[j] == 0)
            result.compatible |= possible & (1u << j);
    }
    return result;
}

struct Visit {
    State state;
    int conflicts;
};
struct Result {
    bool ever;
    bool recurring;
};

Result classify(const Labels& labels, int n) {
    const auto layers = make_layers(labels, n);
    State state;
    int conflicts = 0;
    std::vector<Visit> visited;
    for (;;) {
        // Compare full states at identical phase, including all cell costs.
        for (const auto& past : visited)
            if (past.state == state)
                return {conflicts > 0, conflicts > past.conflicts};
        visited.push_back({state, conflicts});
        for (int h = 0; h < phases; ++h) {
            state = advance(state, layers[h], layers[(h+1) % phases], n);
            if (!state.compatible) ++conflicts;
        }
    }
}

struct Counts {
    int tested = 0;
    int ever = 0;
    int recurring = 0;
};

void enumerate(Labels& labels, int n, int depth, int first, Counts& counts) {
    if (depth == n) {
        Result result = classify(labels, n);
        if (result.recurring && !counts.recurring) {
            std::cout << "first recurring";
            for (int i = 0; i < n; ++i) std::cout << ' ' << labels[i];
            std::cout << '\n';
        }
        if (result.ever && !result.recurring) {
            std::cout << "transient only";
            for (int i = 0; i < n; ++i) std::cout << ' ' << labels[i];
            std::cout << '\n';
        }
        ++counts.tested;
        counts.ever += result.ever;
        counts.recurring += result.recurring;
        return;
    }
    for (int r = first; r <= denominator - (n-depth); ++r) {
        labels[depth] = r;
        enumerate(labels, n, depth+1, r+1, counts);
    }
}
} // namespace

int main() {
    Labels labels{};
    for (int n = 1; n <= max_rows; ++n) {
        Counts counts;
        enumerate(labels, n, 0, 1, counts);
        std::cout << "rows " << n << ", tested " << counts.tested
                  << ", ever " << counts.ever << ", recurring " << counts.recurring
                  << std::endl;
    }
}
