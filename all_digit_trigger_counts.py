"""Count shortest words whose division by b-1 yields a full alphabet at every entry state."""

import argparse
from itertools import combinations_with_replacement


def construction(base):
    word = []
    for i in range((base - 1) // 2):
        word.extend((2 * i, base - 2 - 2 * i))
    word.extend((0, base - 2))
    if base % 2 == 0:
        word.append(1)
    return tuple(word) if base >= 4 else ((0, 1) if base == 2 else (1, 0, 2))


def all_rows_cover(word, base):
    for state in range(base - 1):
        digits = set()
        for value in word:
            quotient, state = divmod(base * state + value, base - 1)
            digits.add(quotient)
        if len(digits) != base:
            return False
    return True


def shortest_words(base):
    """Enumerate the possible visit multiplicities before filling in the path edges."""
    period = base - 1
    length = base if base <= 3 else base + 1
    found = []
    for repeated in combinations_with_replacement(range(period), length - period):
        remaining = [1] * period
        for state in repeated:
            remaining[state] += 1
        minima = [base] * period
        maxima = [-1] * period
        path = []

        def visit(state):
            remaining[state] -= 1
            before = (state - 1) % period
            after = (state + 1) % period
            old_min, old_max = minima[state], maxima[state]
            for digit in range(base):
                next_state = (state + digit) % period
                ends_here = len(path) + 1 == length
                if not ends_here and remaining[next_state] == 0:
                    continue
                minima[state] = min(old_min, digit)
                maxima[state] = max(old_max, digit)
                if remaining[state] == 0:
                    if remaining[before] == 0 and minima[state] >= maxima[before]:
                        continue
                    if remaining[after] == 0 and minima[after] >= maxima[state]:
                        continue
                path.append(digit)
                if ends_here:
                    found.append(tuple(path))
                else:
                    visit(next_state)
                path.pop()
            minima[state], maxima[state] = old_min, old_max
            remaining[state] += 1

        visit(0)
    return sorted(found)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", nargs="*", type=int, default=list(range(2, 11)))
    parser.add_argument("--list", action="store_true", help="display each counted word")
    args = parser.parse_args()
    if min(args.base) < 2:
        parser.error("bases must be at least two")
    for base in args.base:
        words = shortest_words(base)
        if construction(base) not in words or not all(all_rows_cover(w, base) for w in words):
            raise AssertionError(f"long division disagrees in base {base}")
        print(f"base {base}, length {len(words[0])}, count {len(words)}")
        if args.list:
            for w in words:
                print(" ".join(map(str, w)))
