# Moser's worm problem

Only Lean proofs are accepted for this family. Keller's (`keller-2026`, https://github.com/ethan-keller/moser-worm-improved-bounds) is too large to check here. `LeapsInBounds.Proofs.MoserWormKeller` proves that his two theorems imply the statements here.

- **Why not ported.** His proof checks generated certificates (13 MB lower, 22 MB upper, compressed) with `decide +kernel`: his README reports about 4 h (lower, 50 jobs) and 1 h (upper, 12 jobs) on a 64-core machine. That is far over the size limit and the time available for checking here.
- **Palomar.** Palomar's submitter-selectable profiles are 16 (or, for allowlisted accounts, 32) cores, with a budget of about 5.5 h for the whole job, including Mathlib and replay through two kernels; the 64-core profile is operator-only. Palomar also requires a `module` header on every file and at most 10,000 lines per file, which his project (its generated modules are written at verification time) may need changing for. Registering it would need a repository with Keller's proof plus the transfer above, and a Palomar maintainer to choose the larger profile.

A proof that the disk of radius 1/2 is a cover (every unit arc lies within 1/2 of the midpoint of its endpoints, from `eVariationOn.edist_le` and `eVariationOn.Icc_add_Icc`) gives only 0.7854, which is weaker than the known bounds.
