"""Count windows of 9 sqrt(2) whose nine long-division rows all see given digits."""

import argparse
from decimal import Decimal, localcontext

from word_collision_families import certified_digits


def nine_sqrt_two_digits(length):
    """Multiply an exact lower decimal bound by 9; check carry from the unread tail."""
    guard = 8
    while True:
        fraction = certified_digits(length + guard)
        with localcontext() as ctx:
            ctx.prec = len(fraction) + 2
            lower = Decimal("0." + fraction) * 9
        digits = format(lower, "f").split(".")[1]
        if int(digits[-guard:]) + 9 <= 10**guard:
            return digits[:length]
        guard += 8


def division_slots():
    # At cumulative input sum p mod 9, initial row r has remainder (r+p) mod 9.
    # Store the output-digit/row slot that this column refreshes.
    return [
        [
            tuple(9 * ((10 * ((r + p) % 9) + digit) // 9) + r for r in range(9))
            for digit in range(10)
        ]
        for p in range(9)
    ]


def shortest_full_alphabet_words():
    """Generate every length-11 input forcing all ten digits in every quotient row."""
    cardinality = [bin(mask).count('1') for mask in range(1 << 10)]
    transitions = [
        [(1 << ((10 * r + digit) // 9), (r + digit) % 9) for r in range(9)]
        for digit in range(10)
    ]

    def extend(prefix, masks):
        length = len(prefix)
        if length == 11:
            yield prefix
            return
        for digit, steps in enumerate(transitions):
            next_masks = [0] * 9
            for mask, (bit, remainder) in zip(masks, steps):
                seen = mask | bit
                # After this column only 10-len(prefix) columns remain.
                if cardinality[seen] < length:
                    break
                next_masks[remainder] = seen
            else:
                yield from extend(prefix + str(digit), next_masks)

    yield from extend('', [0] * 9)


def scan(digits, starts, widths, all_width, horizon):
    last = [-1] * 90
    counts = dict.fromkeys(widths, 0)
    all_count = 0
    first_all = None
    shortest = None
    p = 0
    slots = division_slots()
    for end, ch in enumerate(digits[:starts + horizon - 1]):
        digit = ord(ch) - ord("0")
        for slot in slots[p][digit]:
            last[slot] = end
        p = (p + digit) % 9

        # Length n ending here starts at end+1-n. It must start no later
        # than the oldest last occurrence among all required (row,digit) pairs.
        limit_seven = min(last[63:72])
        for n in widths:
            start = end + 1 - n
            if 0 <= start < starts and start <= limit_seven:
                counts[n] += 1
        limit_all = min(last)
        start = end + 1 - all_width
        if 0 <= start < starts and start <= limit_all:
            all_count += 1
            if first_all is None:
                first_all = start
        start = min(limit_all, starts - 1)
        if start >= 0:
            candidate = (end + 1 - start, start)
            if candidate[0] <= horizon and (shortest is None or candidate < shortest):
                shortest = candidate
    return counts, all_count, first_all, shortest


def check_by_long_division(digits, starts, widths, all_width, horizon):
    counts = dict.fromkeys(widths, 0)
    all_count = 0
    first_all = None
    shortest = None
    for start in range(starts):
        first_seven = 0
        first_full = 0
        for initial in range(9):
            r = initial
            seen = {}
            for pos, ch in enumerate(digits[start:start + horizon], 1):
                out, r = divmod(10 * r + int(ch), 9)
                seen.setdefault(out, pos)
            first_seven = max(first_seven, seen.get(7, horizon + 1))
            time = max(seen.values()) if len(seen) == 10 else horizon + 1
            first_full = max(first_full, time)
        for n in widths:
            counts[n] += first_seven <= n
        if first_full <= all_width:
            all_count += 1
            if first_all is None:
                first_all = start
        candidate = (first_full, start)
        if first_full <= horizon and (shortest is None or candidate < shortest):
            shortest = candidate
    expected = counts, all_count, first_all, shortest
    if scan(digits, starts, widths, all_width, horizon) != expected:
        raise ArithmeticError("sliding-window statistics disagree with nine-row long division")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list-shortest", action="store_true",
                        help="list all length-11 inputs forcing all ten digits in every row")
    parser.add_argument("--starts", type=int, default=1_000_000)
    parser.add_argument("--widths", type=int, nargs="+", default=[9, 18, 30, 50])
    parser.add_argument("--all-width", type=int, default=11)
    parser.add_argument("--horizon", type=int, default=50,
                        help="maximum length considered for the shortest full-alphabet window")
    args = parser.parse_args()
    if args.list_shortest:
        for word in shortest_full_alphabet_words():
            print(word)
        return
    widths = sorted(set(args.widths))
    if min(args.starts, args.all_width, *widths) < 1 or args.horizon < max(args.all_width, *widths):
        parser.error("use positive starts and widths, and a horizon at least as large as every width")
    digits = nine_sqrt_two_digits(args.starts + args.horizon - 1)
    checked = min(args.starts, 1024)
    check_by_long_division(digits, checked, widths, args.all_width, args.horizon)
    counts, all_count, first, shortest = scan(
        digits, args.starts, widths, args.all_width, args.horizon
    )
    print(f"starts=0..{args.starts-1}, first {checked} checked by nine-row long division")
    for n, count in counts.items():
        print(f"all rows see 7: n={n}, count={count}")
    print(f"all rows see 0..9: n={args.all_width}, count={all_count}")
    if first is not None:
        print(f"earliest: start={first}, word={digits[first:first+args.all_width]}")
    if shortest is None:
        print(f"no full-alphabet window of length <= {args.horizon}")
    else:
        n, start = shortest
        print(f"shortest full-alphabet window: n={n}, start={start}, word={digits[start:start+n]}")


if __name__ == "__main__":
    main()
