"""Four-digit certificates for a specified decimal digit among positive multiples."""
import argparse

from block_graph import strongly_connected_components


def forces_digit(window, multiplier, digit):
    # The fractional tail lies in [window / 10000, (window + 1) / 10000).
    first = multiplier * window // 1000
    last = (multiplier * (window + 1) - 1) // 1000
    return first == last and first % 10 == digit


def forces_seven(window, multiplier):
    return forces_digit(window, multiplier, 7)


def surviving_windows(limit, digit=7):
    windows = [
        window
        for window in range(10000)
        if not any(forces_digit(window, m, digit) for m in range(1, limit + 1))
    ]
    counts = [len(windows)]
    while True:
        prefixes = {window // 10 for window in windows}
        suffixes = {window % 1000 for window in windows}
        kept = [
            window
            for window in windows
            if window // 10 in suffixes and window % 1000 in prefixes
        ]
        if len(kept) == len(windows):
            return counts, kept
        windows = kept
        counts.append(len(windows))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--digit", type=int, choices=range(10), default=7)
    parser.add_argument("--limit", type=int, nargs="+", default=[34, 35])
    args = parser.parse_args()
    if min(args.limit) < 1:
        parser.error("limits must be positive")
    for limit in args.limit:
        counts, windows = surviving_windows(limit, args.digit)
        print(f"Multipliers 1 through {limit}: {counts}")
        print("Remaining windows:", " ".join(f"{window:04d}" for window in windows))
        graph = {window // 10: set() for window in windows}
        for window in windows:
            graph[window // 10].add(window % 1000)
        branching = [len(c) for c in strongly_connected_components(graph)
                     if any(len(graph[i] & c) > 1 for i in c)]
        print("Branching component sizes:", sorted(branching))
