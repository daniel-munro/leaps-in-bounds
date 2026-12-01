"""Reproduce the marking counts from Rote's point order-type symmetry table."""
from fractions import Fraction
from math import ceil, comb, gcd


# Number of projective lines, class of point order types, total number of point
# types, then nontrivial stabilizer frequencies from the corrected Table 6.
# D_k has order 2k; C_k has order k.
ROWS = [
    (7, "real/abstract", 135, {"D1": 26, "D3": 1, "D7": 1, "C3": 2}),
    (8, "real/abstract", 3315, {"D1": 218, "D2": 4, "D4": 1, "D7": 1, "D8": 1, "C2": 4, "C4": 1}),
    (9, "real", 158817, {"D1": 818, "D3": 6, "D9": 1, "C3": 23}),
    (9, "abstract", 158830, {"D1": 818, "D3": 6, "D9": 1, "C3": 24}),
    (10, "real", 14309547, {"D1": 13021, "D2": 27, "D3": 10, "D5": 4, "D9": 1, "D10": 1, "C2": 234, "C3": 84, "C5": 3}),
    (10, "abstract", 14320182, {"D1": 13059, "D2": 27, "D3": 11, "D5": 4, "D9": 1, "D10": 1, "C2": 234, "C3": 93, "C5": 4}),
    (11, "real", 2334512907, {"D1": 75802, "D5": 1, "D11": 1, "C5": 7}),
    (11, "abstract", 2343203071, {"D1": 76186, "D5": 1, "D11": 1, "C5": 12}),
    (12, "abstract", 691470685682, {"D1": 2358210, "D2": 303, "D3": 111, "D4": 7, "D6": 2, "D11": 1, "D12": 1, "C2": 29573, "C3": 3765, "C4": 86, "C6": 7}),
    (13, "abstract", 366477801792538, {"D1": 21954912, "D3": 34, "D13": 1, "C3": 24809}),
]


def marking_count(m, total, histogram):
    frequencies = dict(histogram, C1=total-sum(histogram.values()))
    chamber_mass = Fraction()
    involutions = Fraction()
    positive_halfturns = Fraction()
    odd_fixing_a_line = Fraction()
    odd_fixing_no_line = Fraction()
    for group, number in frequencies.items():
        k = int(group[1:])
        dihedral = group.startswith("D")
        weight = Fraction(number, 2*k if dihedral else k)
        chamber_mass += weight
        if dihedral:
            involutions += k*weight
        for exponent in range(1, k):
            order = k // gcd(k, exponent)
            if order == 2:
                involutions += weight
                positive_halfturns += weight
            elif order % 2:
                if (m-1) % order == 0:
                    odd_fixing_a_line += weight
                else:
                    assert m % order == 0
                    odd_fixing_no_line += weight

    identity = chamber_mass / (1 + comb(m, 2))
    if m % 2:
        assert not positive_halfturns
        two_mass = involutions / ((m+1)//2)
        projective = identity + two_mass + odd_fixing_a_line + odd_fixing_no_line
        result = m*identity + two_mass + odd_fixing_a_line
        assert projective.denominator == 1
        assert result == projective + (m-1)*identity - odd_fixing_no_line
    else:
        two_mass = involutions / (m//2+1)
        result = m*identity + 2*(two_mass-positive_halfturns) + odd_fixing_a_line
        projective = None
    assert result.denominator == 1
    return int(result), projective, identity


if __name__ == "__main__":
    weights = {}
    marked = {}
    for m, kind, total, histogram in ROWS:
        count, projective, weight = marking_count(m, total, histogram)
        weights[m, kind] = weight
        marked[m, kind] = count
        summary = f"{m-1} affine lines, {kind}: {count:,}"
        if projective is not None:
            summary += f"  ({int(projective):,} unmarked projective types)"
        print(summary)

    real_weight = weights[11, "real"]
    nonreal_weight = weights[11, "abstract"] - real_weight
    for m in (11, 12):
        chambers = 1 + m*(m-2) + 3*comb(m, 4)
        real_marked = chambers * real_weight
        nonreal_marked = chambers * nonreal_weight
        lower = ceil(real_marked)
        upper = marked[m+1, "abstract"] - ceil(nonreal_marked)
        print(f"{m} affine lines, real bounds: {lower:,} to {upper:,}")
        real_weight = real_marked / (m+1)
        nonreal_weight = nonreal_marked / (m+1)
