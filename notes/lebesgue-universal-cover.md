# Lebesgue's universal covering problem

## Lower bounds

Every lower bound so far minimizes the area of the convex hull of a few fixed sets of diameter 1 over their placements: a disk and an equilateral triangle (pal-1920, π/8 + √3/4), Reuleaux polygons with 3^k sides (elekes-1994), a disk, triangle and regular pentagon (brass-sharifi-2005, 0.832; xie-2026, 0.833), a disk with a Reuleaux triangle and pentagon (mishra-2026), and those with a Reuleaux heptagon and nonagon added (tomar-2026-lebesgue). Mishra shows that the polygons' hull can have area below 0.8336, so they can't reach 0.8344. Xie's records (356,816 parameter domains with outward-rounded interval bounds) are public at https://github.com/Sheldon-Anderson/lebesgue-universal-cover-new-lower-bound-certificate, but its replay verifier checks hashes, counts and pass fields, not the geometry. A checker that recomputed each domain's interval bound from the records would make a witness format possible, though it would still rest on Brass and Sharifi's normalization of the placements, which would need its own proof.

Tomar's bound has a [Lean proof](https://github.com/tejasvi/lebesgue-cover-bound/blob/10af98606c98ca9ffd0d9f402cae1e2efe74b792/formal/README.md) that includes the normalization of the placements. It splits an 11-dimensional box of placements into a tree, and closes each leaf with a polygon of support points whose area has a quadratic lower bound on the leaf. Checking every leaf in the kernel took about 82,700 hours of processor time for five sets, 1,440 for four and 200 for three. The minimum for the five sets is about 0.8373 numerically, so going further needs other sets.

## Upper bounds

Pál's cover (hexagon of width 1 minus two corners, 2 - 2/√3) is a natural first Lean target. A proof needs that every set of diameter at most 1 lies in a set of constant width 1 (Vrečica 1981), that such a set fits in the hexagon of width 1 in every orientation (Pál), and the 60° rotation argument for the cut corners. None of this is in Mathlib as of 2026-11.
