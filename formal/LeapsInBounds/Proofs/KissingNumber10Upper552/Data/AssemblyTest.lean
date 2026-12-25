import LeapsInBounds.Proofs.KissingNumber10Upper552.Data.Bridge
import LeapsInBounds.Proofs.KissingNumber10Upper552.BV3.BBlock

/-! `tri_cover` and `pair_cover` (INTERFACES.md form) give `UpperBound 10 552`. -/

namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Data

open LeapsInBounds.Proofs.KissingNumber10Upper552.BV3 LeapsInBounds.Proofs.KissingNumber10Upper552.Cover

theorem upper_552_of_covers
    (tri_cover : ∀ x y z : ℝ, 0 ≤ x → x ≤ y → y ≤ z → z ≤ 3 / 4 → 0 ≤ detX x y z →
      eval3 Q10 x y z ≤ 0)
    (pair_cover : ∀ x : ℝ, 0 ≤ x → x ≤ 3 / 4 → eval1 q10 x ≤ 0) :
    LeapsInBounds.KissingNumber.UpperBound 10 552 := by
  have hd10 : (0 : ℝ) < den10 := by exact_mod_cast den_pos.1
  have hd1 : (0 : ℝ) < den1 := by exact_mod_cast den_pos.2.1
  refine upperBound_of_threePoint_b (n := 10) (d := 21) (r := 22) (K := 552) (by norm_num)
    a10 a10_nonneg D10 D10_nonneg g10 b00 b01 b11 b00_nonneg b11_nonneg b01_sq_le ?_ ?_ ?_
  · intro u hu1 hu2
    rw [pair_bridge u]
    apply div_nonpos_of_nonpos_of_nonneg _ hd1.le
    apply pair_cover <;> linarith
  · intro u v t hu1 _ hv1 _ ht1 ht2 hdet huv hvt
    rw [tri_bridge u v t]
    apply div_nonpos_of_nonpos_of_nonneg _ hd10.le
    apply tri_cover <;> try linarith
    unfold detX
    have e1 : 2 * ((u + 1) / 2) - 1 = u := by ring
    have e2 : 2 * ((v + 1) / 2) - 1 = v := by ring
    have e3 : 2 * ((t + 1) / 2) - 1 = t := by ring
    rw [e1, e2, e3]; linarith
  · exact strict10

end LeapsInBounds.Proofs.KissingNumber10Upper552.Data
