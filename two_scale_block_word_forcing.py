"""Check coverage of the entire circle by the two source positions.

All interval endpoints are integers in units of 1/(32*b**3).
"""
from nine_row_all_missing_digits import reachable, target_rows


def source_rows(base, digit):
    if base < 2 or base % 2 or not 0 <= digit < base:
        raise ValueError("use an even base and one of its digits")
    scale = 32*base**3
    first_width = scale//base
    plus_required = (-digit-2) % base
    minus_required = (digit-1) % base
    assert plus_required != minus_required
    plus = {plus_required}
    for index in range(base):
        if index != minus_required and len(plus) < base//2:
            plus.add(index)
    small = []
    for cell in range(base):
        sign = 1 if cell in plus else -1
        anchor = (cell-digit if sign == 1 else cell+digit+1) % base
        assert anchor < base-1
        rank = (cell+1) % base
        shift = anchor * (first_width//base) + 2*(base-1-2*rank)
        small.append((shift,sign))
    rows = []
    for cell, (shift,sign) in enumerate(sorted(small,reverse=True)):
        left = cell*first_width+shift
        constant = (digit+(sign == -1))*first_width - sign*left
        rows.append((sign,constant % scale))
    # Arrange in the alternating order of the actual addition rows.
    left = [row for row in rows if row[0] == 1]
    right = [row for row in rows if row[0] == -1]
    return [r for a,b in zip(left,right) for r in (a,b)]


def gaps(lo, hi, intervals):
    """Open gaps between the given closed intervals in [lo,hi]."""
    end = lo
    result = []
    for a,b in sorted(intervals):
        a,b = max(a,lo),min(b,hi)
        if a > b:
            continue
        if a > end:
            result.append((end,a))
        end = max(end,b)
    if end < hi:
        result.append((end,hi))
    return result


def verify(base, digit):
    rows = source_rows(base,digit)
    scale = 32*base**3
    first = []
    second = []
    for sign,constant in rows:
        for factor, arcs in ((1,first),(base,second)):
            period = scale//factor
            width = period//base
            left = (digit*width-constant if sign == 1 else constant-(digit+1)*width)
            left %= period
            # A unit of margin in x gives a factor-unit margin in the source.
            arcs.append((left+1,left+width-1))
    first.extend((a-scale,b-scale) for a,b in first.copy())
    period = scale//base
    for lo,hi in gaps(0,scale,first):
        lifts = []
        for a,b in second:
            for m in range((lo-b)//period, (hi-a)//period+1):
                lifts.append((a+m*period,b+m*period))
        assert not gaps(lo,hi,lifts), (base,digit,lo,hi)


def main():
    for base in (2,4,6,8,10,16,100,1000):
        for digit in range(base):
            verify(base,digit)
        print(f"base {base}: all {base} source digits, positive interval margin")
    u, v = "0802765191", "4621857000"
    for digit, start in enumerate((2,8,3,3,1,7,5,8,8,3)):
        a,b = int(u[start-1:start+2]), int(v[start-1:start+2])
        assert reachable(digit,3,target_rows(a,b))[-1] == 0
    print("one ten-column word: all ten empty terminal sets, forward and backward")


if __name__ == "__main__":
    main()
