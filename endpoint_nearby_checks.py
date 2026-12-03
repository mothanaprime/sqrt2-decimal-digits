"""Check the sharp critical bound on all binary half-period grids up to length 8."""

from itertools import product
from math import cosh, exp, expm1, log


def peak_response(half, period, speed):
    signs = half + tuple(-value for value in half)
    size = len(signs)
    width = period / size
    decay = exp(-width / speed)
    correlations = [
        sum(value * signs[(i + shift) % size] for i, value in enumerate(signs)) / size
        for shift in range(size)
    ]
    cells = []
    endpoint = 0.0
    for i, left in enumerate(correlations):
        slope = (correlations[(i + 1) % size] - left) / width
        # One cell solves speed * response' + response = left + slope * t.
        advance = (left - speed * slope) * (-expm1(-width / speed)) + slope * width
        cells.append((left, slope, advance))
        endpoint = decay * endpoint + advance

    initial = endpoint / (-expm1(-period / speed))
    value = initial
    peak = abs(value)
    for left, slope, advance in cells:
        correction = value - left + speed * slope
        if correction and slope:
            ratio = speed * slope / correction
            if decay < ratio < 1:
                turning = -speed * log(ratio)
                peak = max(peak, abs(left + slope * turning))
        value = decay * value + advance
        peak = max(peak, abs(value))
    assert abs(value - initial) < 1e-10
    return peak


def check():
    half_period = log(3)
    count = 0
    for speed in (0.3, 1.0, 2.7):
        best = 2 * speed / half_period * log(cosh(half_period / (2 * speed)))
        for size in range(1, 9):
            for half in product((-1, 1), repeat=size):
                peak = peak_response(half, 2 * half_period, speed)
                signs = half + tuple(-value for value in half)
                single_arc = sum(left != right for left, right in zip(signs, signs[1:] + signs[:1])) == 2
                assert peak <= best + 1e-10
                assert (abs(peak - best) < 1e-10) == single_arc
                count += 1
    print(f"{count} profile/speed pairs verified")
    print(f"Critical pair interval: [{log(1.5)/(2*half_period):.9f}, "
          f"{log(2)/(2*half_period):.9f}]")


if __name__ == "__main__":
    check()
