# Lebesgue's universal covering problem

## Lower bounds

- Every lower bound so far minimizes the area of the convex hull of a few fixed sets of diameter 1 over their placements, which caps what each choice of sets can reach. The hull of the disk and the Reuleaux triangle and pentagon can have area below 0.8336, so they can't reach 0.8344 (`mishra-2026`). With a Reuleaux heptagon and nonagon added (`tomar-2026-lebesgue`) the minimum is about 0.8373 numerically, so going further needs other sets.
- The cost grows quickly with the number of sets: checking every leaf of Tomar's Lean proof in the kernel took about 82,700 hours of processor time for five sets, 1,440 for four and 200 for three.
- Xie's records (356,816 parameter domains with outward-rounded interval bounds) are public at https://github.com/Sheldon-Anderson/lebesgue-universal-cover-new-lower-bound-certificate, but the replay verifier there checks hashes, counts and pass fields, not the geometry. The proof also rests on Brass and Sharifi's normalization of the placements.

## Upper bounds

Pál's cover (hexagon of width 1 minus two corners, 2 - 2/√3) is a natural first Lean target. A proof needs that every set of diameter at most 1 lies in a set of constant width 1 (Vrečica 1981), that such a set fits in the hexagon of width 1 in every orientation (Pál), and the 60° rotation argument for the cut corners. None of this is in Mathlib as of 2026-11.
