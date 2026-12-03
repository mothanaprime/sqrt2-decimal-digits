# Reproducing selected computations and Lean lemmas

Start at the repository root. The examples below generate their inputs locally.
The scripts use assertions, so leave Python optimizations off (omit `-O` and
unset `PYTHONOPTIMIZE`). The listed examples ran with CPython 3.9.6 and the
standard library. Other programs in this research archive can have additional
dependencies.

## A first calculation

```sh
python3 digit_hankel_rank.py
```

The [Hankel note](digit-hankel-rank.md) studies rational linear recurrences
in the digits. For the first 1,000 decimal places of √2 the script proves
the exact finite statement $L_{\mathbb Q}(N)=\lceil N/2\rceil$ for every
prefix length from 1 to 1,000. It finds all 500 leading Hankel determinants
nonzero modulo 1,000,000,007. The last residue is 61,894,491. Nonvanishing
modulo this prime implies nonvanishing over the rationals. The separate
asymptotic argument is in the note.

## Further examples

All the following commands were run in the source workspace while preparing
this snapshot. The table reports a small part of the output so readers can
check their runs.

| Command | What to look for |
| --- | --- |
| `python3 joint_digit_hankel.py` | In the [joint recurrence examples](joint-digit-hankel.md), two 120-digit windows offset by 10 give order 65. |
| `python3 prefix_superlinear_order.py` | The [truncation experiment](prefix-superlinear-order.md) gives order 2,559,451,983 at length 12 after stripping factors of 2 and 5. |
| `python3 sharp_tail_sample.py` | In the [height search](sharp-tail-polynomial.md), the row starting with `1 6` gives heights 51 and 28, respectively excluding and allowing the true tail. |
| `python3 binary_sqrt2_fourier_check.py` | The [Fourier certificate](binary-sqrt2-fourier-liminf.md) uses 10, 7 and 7 terminal intervals. Its rational bound exceeds 2.1821. |
| `python3 carry_positive_average.py` | The [cumulative identity](carry-positive-average.md) is checked for 1,000 terms using exact quadratic arithmetic. |
| `python3 carry_peak_tradeoff.py` | The [weighted inequalities](carry-peak-tradeoff.md) are tested through 1,500 terms. Output starts with `1500 143 25`. |
| `python3 carry_prime_read.py` | All three [decoders](carry-prime-read.md) report 1,000 signs, 104 hits and 989 recovered decimal places. |
| `python3 carry_reset_rational_rank.py` | The [rank experiment](carry-reset-rational-rank.md) ends with `512 361694 865259 38014`. |
| `python3 carry_half_counts.py` | A longer computation checks two million decimal places by squaring integer bounds. The two classes of 7 contain 99,800 and 100,178 positions. |

For the larger Fourier computation behind the carry threshold, see the
[window estimate](carry-reset-window-floor.md) and run
`python3 carry_peak_vector.py`. It uses four transforms of length
1,048,576 and can consume substantial memory. This optional run was outside
the checks listed above. The proof also uses the error bounds in the notes.

## Lean 4

Install [elan](https://github.com/leanprover/elan) and Git. The project uses
Lean 4.19.0 and mathlib v4.19.0. A fresh checkout needs network access to
fetch the toolchain and dependencies, and several gigabytes of free space.

```sh
cd Formal
lake exe cache get
lake build DecimalBlocks
lake env lean DecimalBlocks/CarryPeakTradeoff.lean
```

The cache command downloads prebuilt mathlib dependencies. The build and
single-file check succeeded in the source workspace with an existing
dependency cache. Build products are omitted from the archive.

Read the [root imports](Formal/DecimalBlocks.lean) and the
[formalization guide](Formal/README.md) to identify the exact statements.
For example, [CarryPeakTradeoff.lean](Formal/DecimalBlocks/CarryPeakTradeoff.lean)
checks a convexity estimate and a finite Abel comparison under explicit
hypotheses. Applying those hypotheses to the actual decimal expansion still
uses written arguments. The repository contains no formal proof that 7
occurs infinitely often in √2. Finite computations cannot settle that question.
