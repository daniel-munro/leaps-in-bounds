module
public import LeapsInBounds.Proofs.B410.Eight

@[expose] public section

namespace LeapsInBounds.Proofs.B410

open Catalog Generate

theorem profile9_checked : ∀ z < 6, run z (verify catalog11 11) (profile 9) = true := by
  intro z hz
  interval_cases z <;> decide +kernel

theorem profile10_checked : ∀ z < 6, run z (verify catalog11 11) (profile 10) = true := by
  intro z hz
  interval_cases z <;> decide +kernel

theorem passDual : Catalog.every (fun i => pass11 (41 + i)) 40 = true := by
  decide +kernel

theorem passW1 : Catalog.every (fun i => pass11 (81 + i)) 87 = true := by
  decide +kernel

theorem pass11_checked (i) (hi : 41 ≤ i) (hu : i < 168) : pass11 i = true := by
  by_cases h : i < 81
  · simpa only [Nat.add_sub_of_le hi] using every_eq.mp passDual (i-41) (by omega)
  simpa only [Nat.add_sub_of_le (show 81 ≤ i by omega)] using every_eq.mp passW1 (i-81) (by omega)
