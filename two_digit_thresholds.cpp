// C++17. With no arguments, prints the exact threshold for each two-digit word as CSV.
// With BLOCK, searches its threshold. With BLOCK LIMIT, classifies a single limit.
// The single-word modes accept one, two, or three digits, including leading zeros.
#include <algorithm>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

struct Rational {
    int numerator, denominator;
    bool operator<(const Rational& x) const {
        return std::int64_t(numerator) * x.denominator <
               std::int64_t(x.numerator) * denominator;
    }
    int floor_multiple(int m) const {
        return int(std::int64_t(m) * numerator / denominator);
    }
    Rational times_ten_minus(int digit) const {
        return {10 * numerator - digit * denominator, denominator};
    }
};

struct Interval { Rational left, right; };

// Delete all open forbidden intervals for one multiplier from the existing gaps.
// Every endpoint is rational, so endpoint conventions cannot change an irrational orbit.
void restrict_gaps(std::vector<Interval>& gaps, int block, int scale, int m,
                   std::vector<Interval>& result) {
    result.clear();
    for (const auto& gap : gaps) {
        Rational left = gap.left;
        int last = std::min(m - 1, gap.right.floor_multiple(m));
        for (int j = gap.left.floor_multiple(m); j <= last; ++j) {
            Rational start{scale * j + block, scale * m};
            Rational end{start.numerator + 1, start.denominator};
            if (!(start < gap.right)) break;
            if (!(left < end)) continue;
            if (left < start) result.push_back({left, start});
            left = end;
        }
        if (left < gap.right) result.push_back({left, gap.right});
    }
    gaps.swap(result);
}

std::vector<Interval> markov_pieces(const std::vector<Interval>& gaps) {
    // Track forward orbits of all relevant endpoints until they repeat or leave
    // the closure of the allowed set. Discontinuities at tenths are cut too.
    auto in_closure = [&](Rational x) {
        auto i = std::lower_bound(gaps.begin(), gaps.end(), x,
            [](const Interval& gap, Rational v) { return gap.right < v; });
        return i != gaps.end() && !(x < i->left);
    };
    std::set<Rational> cuts;
    auto add_orbit = [&](Rational x) {
        while (in_closure(x) && cuts.insert(x).second) {
            x = x.times_ten_minus(x.floor_multiple(10));
        }
    };
    for (const auto& gap : gaps) {
        add_orbit(gap.left);
        add_orbit(gap.right);
    }
    for (int i = 0; i <= 10; ++i) add_orbit({i, 10});

    std::vector<Interval> pieces;
    for (const auto& gap : gaps) {
        Rational left = gap.left;
        for (auto it = cuts.upper_bound(left); it != cuts.end() && !(gap.right < *it); ++it) {
            pieces.push_back({left, *it});
            left = *it;
        }
    }
    return pieces;
}

struct Classification {
    int pieces, cyclic = 0, branching = 0;
};

Classification classify(int block, int scale, int limit) {
    std::vector<Interval> gaps{{{0,1},{1,1}}}, scratch;
    for (int m = 1; m <= limit; ++m) restrict_gaps(gaps, block, scale, m, scratch);
    auto pieces = markov_pieces(gaps);
    int count = int(pieces.size());
    std::vector<std::vector<int>> forward(count), reverse(count);
    for (int i = 0; i < count; ++i) {
        const auto& p = pieces[i];
        int digit = p.left.floor_multiple(10);
        auto lo = p.left.times_ten_minus(digit);
        auto hi = p.right.times_ten_minus(digit);
        // An edge means the image contains the entire open target. By the
        // forward endpoint closure, partial interior intersections are impossible.
        auto j = std::lower_bound(pieces.begin(), pieces.end(), lo,
            [](const Interval& e, Rational v) { return e.left < v; });
        for (; j != pieces.end() && !(hi < j->right); ++j) {
            int k = int(j - pieces.begin());
            forward[i].push_back(k);
            reverse[k].push_back(i);
        }
    }

    // Iterative Kosaraju algorithm. A strongly connected component with two
    // internal successor choices gives uncountably many surviving paths.
    std::vector<bool> seen(count);
    std::vector<int> order;
    for (int start = 0; start < count; ++start) {
        if (seen[start]) continue;
        seen[start] = true;
        std::vector<std::pair<int,int>> stack{{start,0}};
        while (!stack.empty()) {
            int u = stack.back().first;
            int& next = stack.back().second;
            if (next == int(forward[u].size())) {
                order.push_back(u);
                stack.pop_back();
            } else {
                int v = forward[u][next++];
                if (!seen[v]) { seen[v] = true; stack.emplace_back(v,0); }
            }
        }
    }
    std::vector<int> component(count,-1);
    Classification result{count};
    for (auto it = order.rbegin(); it != order.rend(); ++it) {
        int start = *it;
        if (component[start] != -1) continue;
        std::vector<int> members{start};
        component[start] = start;
        for (size_t j=0; j<members.size(); ++j) {
            for (int v : reverse[members[j]]) {
                if (component[v] == -1) {
                    component[v] = start;
                    members.push_back(v);
                }
            }
        }
        int max_internal = 0;
        for (int u : members) {
            int internal = 0;
            for (int v : forward[u]) internal += component[v] == start;
            max_internal = std::max(max_internal, internal);
        }
        result.cyclic += max_internal >= 1;
        result.branching += max_internal >= 2;
    }
    return result;
}

struct Threshold {
    int value;
    Classification before, after;
};

Threshold threshold(int block, int scale) {
    // The standard single-block bound is 11 * scale - 1;
    // verify the upper endpoint rather than assuming it. Lower endpoint M=0
    // has no constraints and therefore allows every irrational.
    int lower = 0, upper = 11 * scale - 1;
    auto unsuccessful = classify(block,scale,lower);
    auto successful = classify(block,scale,upper);
    if (!unsuccessful.branching || successful.branching)
        throw std::runtime_error("initial bounds do not bracket a threshold");
    while (upper-lower > 1) {
        int middle = (lower+upper)/2;
        auto trial = classify(block,scale,middle);
        if (trial.branching) { lower=middle; unsuccessful=trial; }
        else { upper=middle; successful=trial; }
    }
    return {upper, unsuccessful, successful};
}

int main(int argc, char** argv) {
    try {
        if (argc==2 || argc==3) {
            std::string word(argv[1]);
            if (word.empty() || word.size()>3 || word.find_first_not_of("0123456789")!=std::string::npos)
                throw std::invalid_argument("BLOCK must consist of one to three decimal digits");
            int scale=1;
            for (size_t i=0; i<word.size(); ++i) scale*=10;
            if (argc==2) {
                auto answer=threshold(std::stoi(word),scale);
                std::cout<<"block="<<word<<" threshold="<<answer.value
                         <<" branching_below="<<answer.before.branching
                         <<" branching_at="<<answer.after.branching<<"\n";
                return 0;
            }
            std::string limit_text(argv[2]);
            if (limit_text.empty() || limit_text.find_first_not_of("0123456789")!=std::string::npos)
                throw std::invalid_argument("LIMIT must be a nonnegative integer");
            int limit=std::stoi(limit_text);
            if (limit<0 || limit>20000) throw std::invalid_argument("LIMIT must be in [0,20000]");
            auto c=classify(std::stoi(word),scale,limit);
            std::cout<<"block="<<word<<" limit="<<limit<<" pieces="<<c.pieces
                     <<" cyclic_components="<<c.cyclic<<" branching_components="<<c.branching<<"\n";
            return 0;
        }
        if (argc!=1) throw std::invalid_argument("use no arguments, BLOCK, or BLOCK LIMIT");
        std::vector<Threshold> results(100);
        // x -> 1-x exchanges each block w with its digitwise 9-complement.
        for (int b=0;b<50;++b) {
            results[99-b]=results[b]=threshold(b,100);
        }
        std::cout<<"block,threshold,pieces_below,cyclic_components_below,branching_components_below,"
                   "pieces_at,cyclic_components_at,branching_components_at\n";
        for (int b=0;b<100;++b) {
            auto r=results[b];
            std::cout<<std::setfill('0')<<std::setw(2)<<b<<','<<r.value<<','<<r.before.pieces<<','
                     <<r.before.cyclic<<','<<r.before.branching<<','<<r.after.pieces<<','
                     <<r.after.cyclic<<','<<r.after.branching<<"\n";
        }
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<"\n";
        return 1;
    }
}
