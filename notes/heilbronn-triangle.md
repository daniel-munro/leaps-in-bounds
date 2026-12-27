# Heilbronn triangle problem in a triangle

- **Where the ear bounds stop.** The affine-perimeter argument (`Proofs/HeilbronnTriangleAffine.lean`) gives b h^3 <= 27. Only hulls of area about 3/4 of the triangle (midpoint parabolas) come close to it, while the triangulation needs an area of at least (2n - h - 2) b, close to 1 at the critical h, which is why each tangent direction is also weighted by its slope.
- Not proved: the best weight solves W'' = -c/(1 + W)^3 and, numerically, would gain only about 1% more. For h not divisible by 3 the sharp ear constant is probably smaller than 27/h^3.
- n = 8: the upper bound is a subdivision search (Chen, Zeng and Zhou 2013). The conjectured value, twice the real root of a septic, has only numerical support (Sudermann-Merx, arXiv:2607.15021) and Ethan Hendren's AI-assisted branch and bound (November 2026), which nobody is known to have checked independently.
- See also the [square version](heilbronn-square.md).
