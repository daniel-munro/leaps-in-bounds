import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.Tri
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.Pair
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Data
open LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
theorem tri_cover : ∀ x y z : ℝ, 0 ≤ x → x ≤ y → y ≤ z → z ≤ 3/4 → 0 ≤ detX x y z → eval3 Q10 x y z ≤ 0 :=
  R10.tri_cover10
theorem pair_cover : ∀ x : ℝ, 0 ≤ x → x ≤ 3/4 → eval1 q10 x ≤ 0 :=
  R10.pair_cover10
end LeapsInBounds.Proofs.KissingNumber10Upper552.Data
