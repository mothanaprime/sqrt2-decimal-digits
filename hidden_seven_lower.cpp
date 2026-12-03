// Exhaust all lists of at most seven nonzero labels. Every cut is necessary
// even if both inputs are required to be irrational with a common right tail.
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using Labels = std::bitset<101>;
Labels observed[4][1010];
std::vector<Labels> requirements;
std::array<long long, 8> visits{};
std::array<int, 5> new_cuts{};

struct Pair {
    int phase;
    int left;
    int right;
    int depth;
    Labels differences;
};

// Prepend digits to two tails in cells left and right on the 1/101 grid.
// Each stored path is realizable starting from the same arbitrary irrational
// tail in a diagonal cell. One path per state suffices to find a witness.
Labels find_requirement(const Labels& chosen) {
    bool seen[4][101][101]{};
    std::vector<Pair> queue;
    for (int phase = 0; phase < 4; ++phase) {
        for (int cell = 0; cell < 101; ++cell)
            queue.push_back({phase, cell, cell, 0, {}});
    }
    Labels best;
    int shortest = 4;
    for (std::size_t i = 0; i < queue.size(); ++i) {
        const Pair tail = queue[i];
        if (tail.depth >= shortest) break;
        const int phase = (tail.phase + 3) % 4;
        for (int c = tail.left; c < 1010; c += 101) {
            for (int d = tail.right; d < 1010; d += 101) {
                Labels diff = tail.differences | (observed[phase][c] ^ observed[phase][d]);
                if ((diff & chosen).any()) continue;
                if (diff[0]) {
                    diff.reset(0);
                    if (diff.none()) throw std::logic_error("empty difference set");
                    if (best.none() || diff.count() < best.count()) best = diff;
                    shortest = tail.depth + 1;
                    continue;
                }
                const int a = std::min(c, d) / 10;
                const int b = std::max(c, d) / 10;
                if (best.none() && a != b && !seen[phase][a][b]) {
                    seen[phase][a][b] = true;
                    queue.push_back({phase, a, b, tail.depth + 1, diff});
                }
            }
        }
    }
    if (best.none()) throw std::runtime_error("unexcluded list, proof incomplete");
    ++new_cuts[shortest];
    return best;
}

void exclude(const Labels& chosen, Labels available, int remaining) {
    ++visits[remaining];
    Labels required;
    for (const auto& row : requirements) {
        if ((row & chosen).none()) {
            required = row;
            break;
        }
    }
    if (required.none()) {
        required = find_requirement(chosen);
        requirements.push_back(required);
    }
    if (!remaining) return;
    // Partition all possible extensions by their first label in this cut.
    for (int r = 1; r <= 100; ++r) {
        if (!available[r] || !required[r]) continue;
        available.reset(r);
        Labels next = chosen;
        next.set(r);
        exclude(next, available, remaining - 1);
    }
}
}

int main() {
    int power = 1;
    for (int phase = 0; phase < 4; ++phase) {
        for (int cell = 0; cell < 1010; ++cell) {
            for (int r = 0; r <= 100; ++r) {
                const int t = (cell + 10 * power * r) % 1010;
                observed[phase][cell][r] = 707 <= t && t < 808;
            }
        }
        power = 10 * power % 101;
    }
    // If the original digit 7 produces no light, some other digit at the
    // same tail also produces no light. Two phases suffice as initial cuts.
    for (int phase = 0; phase < 2; ++phase) {
        for (int cell = 707; cell < 808; ++cell) {
            Labels row = observed[phase][cell];
            row.reset(0);
            if (std::find(requirements.begin(), requirements.end(), row) == requirements.end())
                requirements.push_back(row);
        }
    }
    std::cout << "Initial requirements " << requirements.size() << '\n';
    Labels available;
    available.set();
    available.reset(0);
    exclude({}, available, 7);
    for (int depth = 1; depth <= 4; ++depth)
        std::cout << "New requirements at depth " << depth << " = " << new_cuts[depth] << '\n';
    for (int used = 0; used <= 7; ++used)
        std::cout << "Nodes with " << used << " labels = " << visits[7-used] << '\n';
    std::cout << "All lists of size at most seven excluded. Total requirements "
              << requirements.size() << '\n';
}
