"""Independent finite check using sums of the unreflected gaps. Python 3.9+."""

from itertools import product


def gaps(scale):
    m = 58 * scale
    return set(range(1, m)) | {k * scale - 1 for k in (73, 109, 110, 116)}


def check_scale(scale, last_order=12):
    gapset = gaps(scale)
    m = 58 * scale
    genus = len(gapset)
    assert genus == m + 3 and max(gapset) == 2 * m - 1
    assert m not in gapset and set(range(1, m)) <= gapset
    totals = {0}
    successful = []
    print(f"scale {scale}, genus {genus}")
    print("order   distinct sums   threshold   excess")
    for n in range(1, last_order + 1):
        totals = {a + b for a, b in product(totals, gapset)}
        threshold = (2 * n - 1) * (genus - 1)
        excess = len(totals) - threshold
        expected = (1, 0, 1, 0, 0, 1, 0)[n - 1] if n <= 7 else 46 - 6 * n
        assert excess == expected, (scale, n, len(totals), excess)
        if n >= 2 and excess > 0:
            successful.append(n)
        print(f"{n:5d} {len(totals):15d} {threshold:11d} {excess:8d}")
    assert successful == [3, 6]


if __name__ == "__main__":
    for dilation in (1, 2, 3):
        check_scale(dilation)
