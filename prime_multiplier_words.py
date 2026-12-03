"""Count two overlapping decimal word patterns in exact prefixes of p sqrt(2)."""

import argparse
from math import isqrt, sqrt
import sys


def primes_between(lower, upper):
    sieve = bytearray([1]) * (upper + 1)
    sieve[:2] = b"\x00\x00"
    for i in range(2, isqrt(upper) + 1):
        if sieve[i]:
            start = i * i
            sieve[start::i] = bytes((upper - start) // i + 1)
    return (i for i in range(lower + 1, upper + 1) if sieve[i])


def count_overlaps(digits, word):
    start = 0
    total = 0
    while True:
        pos = digits.find(word, start)
        if pos == -1:
            return total
        total += 1
        start = pos + 1


def run(k, lower):
    positions = 10**k
    digits_needed = positions + k - 1
    guard = len(str(2 * lower)) + 8
    modulus = 10**digits_needed
    scale = 10**guard
    root = isqrt(2 * (modulus * scale) ** 2)
    words = ["7" * (k - 1) + "3", "7" * k]
    missing = [0, 0]
    hits = [0, 0]
    covered_total = 0
    covered_squares = 0
    samples = 0
    for p in primes_between(lower, 2 * lower):
        truncation = p * root // scale
        if truncation != (p * (root + 1) - 1) // scale:
            truncation = isqrt(2 * (p * modulus) ** 2)
        digits = str(truncation % modulus).zfill(digits_needed)
        seen = bytearray(positions)
        label = 0
        for i, digit in enumerate(digits):
            label = (10 * label + ord(digit) - ord("0")) % positions
            if i >= k - 1:
                seen[label] = 1
        covered = seen.count(1)
        covered_total += covered
        covered_squares += covered * covered
        samples += 1
        for index, word in enumerate(words):
            count = count_overlaps(digits, word)
            hits[index] += count
            missing[index] += count == 0
    mean = covered_total / samples
    sd = sqrt(max(0.0, covered_squares / samples - mean * mean))
    for word, absent, total in zip(words, missing, hits):
        print(f"{k},{positions},{lower},{samples},{word},{absent},{total},"
              f"{mean / positions:.6f},{sd / positions:.6f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="+")
    parser.add_argument("--lower", type=int, default=20000)
    args = parser.parse_args()
    if min(args.k) < 1 or args.lower < 2:
        parser.error("word lengths must be positive and the interval lower bound at least 2")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    print("k,positions,lower,primes,word,absent,total_occurrences,mean_coverage,sd_coverage")
    for k in args.k:
        run(k, args.lower)
