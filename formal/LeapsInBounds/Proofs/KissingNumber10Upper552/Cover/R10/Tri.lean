import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.Root
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.K0
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.K1
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.K2
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.K3
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.K4
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.K5
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.K6
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.K7
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.K8
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.K9
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.K10
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.K11
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.K12
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.K13
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.K14
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.K15
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.K16
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10.K17
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10
open LeapsInBounds.Proofs.KissingNumber10Upper552.Cover LeapsInBounds.Proofs.KissingNumber10Upper552.Data
theorem hP10 : P10.ok = true := by decide +kernel
theorem tri_cover10 : ∀ x y z : ℝ, 0 ≤ x → x ≤ y → y ≤ z → z ≤ 3 / 4 → 0 ≤ detX x y z → eval3 Q10 x y z ≤ 0 := by
  intro x y z h0 h1 h2 h3 h4
  rw [← Q10S_eq, eval3_sc3]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (cover_of_good P10 Q10S S10 S10_eq hs10 hX10 hD10 hDs10
    (good_chunks P10 hP10 Q10S S10 (tt TTn) CT 444 (by decide +kernel) fun k hk => (rj (rj (rj (rj (rj (rj (rj (rj (rj (rj (rj (rj (rj (rj (rj (rj (rj m0 m26) m46) m72) m101) m126) m149) m174) m201) m222) m248) m275) m298) m322) m348) m375) m409) m436) k (Nat.zero_le k) hk) x y z h0 h1 h2 h3 h4)
end LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.R10
