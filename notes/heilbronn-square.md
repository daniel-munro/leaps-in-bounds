# Heilbronn triangle problem in a square

## Status

- Upper bounds for n = 10 to 36 below Kung's and Goldberg's 1/(n - 1) are proved in Lean (`Proofs/HeilbronnHull.lean`, 2026-11-30, by Claude): with h hull vertices, the triangulation gives 2n - h - 2 triangles (b <= 1/(2n - h - 2)), and the hull polygon has L1 perimeter at most 4, so an ear of area at most 8/h^2. The bound is max over h of min(1/(2n - h - 2), 8/h^2), e.g. 1/10 for n = 10 and 1/50 for n = 36, of order 1/(2n - 4 sqrt(n)). For n = 9 it gives only 1/8. Sharper ear bounds for convex h-gons in the square (the regular-polygon value is far smaller than 8/h^2) would improve every n.
- Every lower bound for n = 3 to 36 is certified from the configurations in Stead's tables (`stead-heilbronn-square`), whose points.txt files give exact decimal coordinates. The least area of those coordinates, computed exactly, matches the tables' value for every n. For n = 11 and 16 the decimals approximate simple fractions (Goldberg's 1/27 grid and Beyleveld's 7/341 configuration), and the certificates use the fractions, so they reach the exact values.
- Optimal configurations have irrational coordinates, so other certificates give the least area of the decimal coordinates rounded down to ten significant digits.
- The checker computes all n choose 3 determinants in exact rational arithmetic: n = 36 takes well under a second, so n in the hundreds would be fine too.
- Upper bounds need Lean proofs (see `certificates/blocked.yml` for n = 5 to 8). The easiest targets: H(3) = H(4) = 1/2, since every triangle in the unit square has area at most 1/2; and Kung's H(n) <= 1/(n - 1) for n >= 9 (via Goldberg 1972: some point is inside the square, since a side can't hold three points, and the lines from it through the other points cut the square into n - 1 pieces). For n <= 14, H(n) <= H(8) = (√13 - 1)/36 is stronger, given a proof for n = 8.

## Ideas

- Stead's tables are being improved quickly (many records from August to November 2026, several by AI-assisted searches), so check them for new records before searching. The values there for n = 61, 65 and 75 are below those for n + 1, which can't be optimal, since deleting a point never decreases the least area: those n are easy improvements by deleting a point from the n + 1 record, if the family is extended past 36.
- Asenath Tal's 2009 Technion MSc thesis (report MSC-2009-08) had the best known configurations for n = 17 to 22 until 2026, according to the Wolfram Demonstration Heilbronn Triangles in the Unit Square, but its PDF is no longer online. If a copy turns up, its configurations would fill in the history for n = 17 to 22.
- Tie-system polishing (solving the equations that make the smallest triangles equal, to high precision) is what the current records use to squeeze out the last digits.

## A strip bound for 36 points

The exact eight-point theorem of [Dehbi and Zeng](https://doi.org/10.1007/s11424-022-1220-7) implies
$H(36) \le (\sqrt{13}-1)/180$. Partition the square into five vertical strips of width $1/5$,
assigning each internal boundary to just one strip. Since $36>5\cdot7$, one strip contains at least
eight points. Stretch that strip horizontally by five to obtain a unit square. The eight-point
theorem supplies a triangle of area at most $(\sqrt{13}-1)/36$ there. Undoing the stretch divides
its area by five. This improves the catalogued $1/50$, since $13<(23/5)^2$.

The 36-point value is a direct corollary. Dehbi and Zeng prove the eight-point theorem.
For the general use of scaled rectangles to bound point counts, see
[Modir, Monji and Kocuk](https://optimization-online.org/wp-content/uploads/2025/12/Heilbronn-manuscript.pdf).
Submitted by KOTA TOYADA (@KOTATOYADA) with OpenAI Codex.
