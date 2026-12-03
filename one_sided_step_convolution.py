"""Certify the half-cell step measures in one-sided-step-convolution.md."""

from fractions import Fraction
from math import sqrt


WEIGHTS_48 = (
    604, 302, 227, 189, 165, 149, 136, 127, 119, 112, 106, 102, 97, 94,
    90, 87, 85, 82, 80, 78, 115, 143, 181, 249, 510, 0, 0, 0, 0, 0, 6,
    21, 30, 35, 38, 41, 42, 43, 44, 44, 43, 41, 36, 27, 0, 0, 0, 0, 0,
)

WEIGHTS_74 = (
    10000, 5000, 3750, 3125, 2735, 2461, 2256, 2095, 1964, 1855, 1762,
    1682, 1612, 1550, 1495, 1445, 1400, 1359, 1321, 1286, 1254, 1224,
    1197, 1171, 1146, 1123, 1102, 1081, 1062, 1044, 1285, 1586, 1839,
    2126, 2501, 3069, 4165, 8454, 0, 0, 0, 0, 0, 0, 0, 0, 0, 207, 322,
    396, 447, 485, 513, 534, 551, 564, 574, 582, 589, 592, 593, 586,
    571, 546, 507, 447, 348, 111, 0, 0, 0, 0, 0, 0, 0,
)


WEIGHTS_296 = (
    10000, 5000, 3750, 3125, 2734, 2461, 2256, 2095, 1964, 1855, 1762, 1682, 1612, 1550,
    1494, 1445, 1399, 1358, 1321, 1286, 1254, 1224, 1196, 1170, 1146, 1123, 1101, 1081,
    1061, 1043, 1026, 1009, 993, 978, 964, 950, 937, 924, 912, 901, 889, 878,
    868, 858, 848, 839, 830, 821, 812, 804, 796, 788, 781, 773, 766, 759,
    752, 746, 739, 733, 727, 721, 715, 709, 704, 698, 693, 688, 683, 678,
    673, 668, 664, 659, 655, 650, 646, 642, 638, 634, 630, 626, 622, 618,
    615, 611, 607, 604, 601, 597, 594, 591, 587, 584, 581, 578, 575, 572,
    569, 566, 563, 561, 558, 555, 553, 550, 547, 545, 542, 540, 537, 535,
    533, 530, 528, 526, 523, 521, 519, 529, 623, 674, 715, 751, 786, 820,
    853, 886, 921, 956, 993, 1032, 1073, 1117, 1165, 1218, 1275, 1339, 1412, 1495,
    1591, 1706, 1846, 2024, 2259, 2592, 3123, 4180, 8391, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 55, 89, 115, 134, 151, 164, 176, 187, 196, 205, 212,
    219, 226, 231, 237, 241, 246, 250, 254, 257, 261, 264, 267, 269, 272,
    274, 277, 279, 280, 282, 284, 286, 287, 288, 290, 291, 292, 293, 294,
    295, 296, 297, 298, 298, 299, 300, 300, 301, 301, 302, 302, 303, 303,
    303, 304, 303, 303, 302, 301, 299, 298, 296, 294, 291, 288, 285, 281,
    278, 273, 268, 263, 257, 250, 242, 233, 224, 213, 200, 185, 167, 145,
    117, 73, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0,
)


def verify(weights):
    m = len(weights) - 1
    c = [sum(weights[i] * weights[j - i] for i in range(j + 1))
         for j in range(m + 1)]
    mid_left = [c[j] + c[j + 1] + 2 * weights[0] * (weights[j] - weights[j + 1])
                for j in range(m)]

    # With coordinates doubled, the overlap length is twice its original value.
    cells = [(max(0, 2 * i - 1), min(2 * m, 2 * i + 1), w)
             for i, w in enumerate(weights) if w]
    step_square = []
    for s in range(2 * m + 1):
        total = 0
        for left, right, w in cells:
            for other_left, other_right, other_w in cells:
                overlap = min(right, s - other_left) - max(left, s - other_right)
                total += w * other_w * max(0, overlap)
        step_square.append(total)

    for j in range(m):
        cross_left = 2 * weights[0] * weights[j]
        cross_right = 2 * weights[0] * weights[j + 1]
        observed = (step_square[2*j] + cross_left, step_square[2*j + 1] + cross_left,
                    step_square[2*j + 1] + cross_right, step_square[2*j + 2] + cross_right)
        predicted = (2 * c[j], mid_left[j], c[j] + c[j + 1], 2 * c[j + 1])
        if observed != predicted:
            raise ValueError(f"half-cell density mismatch in cell {j}")

    twice_floor = min(2 * min(c), min(mid_left))
    twice_mass = 2 * sum(weights) - weights[-1]
    mass_squared = Fraction(twice_mass**2, 2 * m * twice_floor)
    if mass_squared >= Fraction(4 * 113, 355):  # pi < 355/113
        raise ValueError("the mass bound does not improve the inverse-square-root density")
    return min(c), min(mid_left), mass_squared


if __name__ == "__main__":
    for weights in (WEIGHTS_48, WEIGHTS_74, WEIGHTS_296):
        min_integer, min_mid_left, mass_squared = verify(weights)
        if weights == WEIGHTS_296 and mass_squared >= Fraction(5, 4):
            raise ValueError("the refined weights do not reach the 5/4 bound")
        print(f"m={len(weights)-1}, min c={min_integer}, min twice middle-left={min_mid_left}, "
              f"mass²={mass_squared}, mass={sqrt(mass_squared):.12f}")
