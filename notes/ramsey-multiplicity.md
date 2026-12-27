# Ramsey multiplicity constants

## Limits of the checker

- For a 0/1 Cayley graph the checker counts cliques in the neighborhood of 0, which is fast. Fractional densities fall back to a slower weighted recursion over the group.
- The record constructions for c₄ since 2024 (McKay's, and those on Tao's page 89a) are step graphons with thousands of parts and fractional densities, not Cayley graphs, and are too slow for it. So are the later 2026 records for c₆ (SK, SCiEL) and Pinho's for c₇. Van Horn's 0/1 Cayley graph for c₇ on Z₂¹⁰ takes about 2.5 minutes.
- Densities are counted over all maps of t vertices to the parts, not only injective ones, so a graph's own diagonal (each part monochromatic, blue) counts. The graph6 format means red edges between parts and blue inside them.

For t ≥ 4, the lower bounds come from flag algebra computations (Sperfeld, Nieß, Vaughan's Flagmatic, Grzesik, Lee, Lidický and Volec, and 2026 entries on Tao's pages). Each needs a Lean proof.

## Pitfalls

- Deza, Franek and Liu's text gives 0.74444·2⁻¹⁴ for c₆, but their coloring's exact value is 25578849643·2⁻⁴⁹ ≈ 0.744443·2⁻¹⁴, slightly larger; the recorded value is their Prop. 1's 0.7445·2⁻¹⁴.
- A referee value of 0.715527·2⁻²⁰ for c₇ from Franek's coloring is below its exact value 786730270789·2⁻⁶⁰, so it isn't recorded.
- Franek credits c₅ < 0.8801·2⁻⁹ to Jagger, Šťovíček and Thomason (1996), but it is in Thomason (1997, Section 6), as is c₆ < 0.7641·2⁻¹⁴. The 1996 paper's only value is 0.835·2^(1−C(t,2)), for every t ≥ 6 (remark after Theorem 12).
