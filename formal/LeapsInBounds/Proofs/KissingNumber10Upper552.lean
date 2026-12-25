import LeapsInBounds.Proofs.KissingNumber10Upper552.Data.AssemblyTest
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.Cover10

/-!
# τ(10) ≤ 552, kernel-checked

The Bachoc–Vallentin three-point semidefinite bound in dimension 10 at degree 21
(certificate of U. Nyam-Osor, Zenodo 10.5281/zenodo.24187437 and 24201696, re-rounded here to
48-bit dyadic LDL factors so that every block is positive semidefinite by construction):
* `BV3.upperBound_of_threePoint_b`: the dimension-n three-point bound with a 2x2 PSD block
  (ported from K. Hashimoto, kissing-spherical-lean4 v1.0.0, MIT, Zenodo 10.5281/zenodo.24816068,
  and extended with the block; MIT notice in `BV3/Defs.lean`);
* `Data`: the certificate, the polynomials computed from it, and the identity between the
  three-point kernel and explicit integer polynomials (`tri_bridge`, `pair_bridge`, `strict10`);
* `Cover`: Bernstein subdivision covers checked by `decide +kernel` (`tri_cover`, `pair_cover`).
  The elaborators in `Cover/Fast.lean` only build literals; each literal is tied to the value it
  stands for by a kernel-checked equality (`Q10S_eq`, `S10_eq`, `q10L_eq`).
-/

namespace LeapsInBounds.Proofs.KissingNumber10Upper552

theorem kissing_10_upper_552 : LeapsInBounds.KissingNumber.UpperBound 10 552 :=
  Data.upper_552_of_covers Data.tri_cover Data.pair_cover

end LeapsInBounds.Proofs.KissingNumber10Upper552
