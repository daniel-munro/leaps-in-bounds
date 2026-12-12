module

public import LeapsInBounds.Proofs.U11.Common
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

namespace LeapsInBounds.Proofs.U11

open LeapsInBounds.Proofs.U10

/-- Reflection in the midpoint of the two centers interchanges their two
distinct common unit neighbors. -/
private theorem rhombus_sum {a b p q : Plane} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = 1) (haq : dist a q = 1)
    (hbp : dist b p = 1) (hbq : dist b q = 1) : p + q = a + b := by
  let reflect (t : Plane) := a + b - t
  have image (t : Plane) (hat : dist a t = 1) (hbt : dist b t = 1) :
      reflect t = p ∨ reflect t = q := by
    have h₁ : dist (reflect t) a = 1 := by
      rw [dist_eq_norm, show reflect t - a = b - t by dsimp [reflect]; abel,
        ← dist_eq_norm, hbt]
    have h₂ : dist (reflect t) b = 1 := by
      rw [dist_eq_norm, show reflect t - b = a - t by dsimp [reflect]; abel,
        ← dist_eq_norm, hat]
    exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hpq
      (by rwa [dist_comm]) (by rwa [dist_comm]) h₁
      (by rwa [dist_comm]) (by rwa [dist_comm]) h₂
  rcases image p hap hbp with fixedP | exchanged
  · rcases image q haq hbq with exchanged | fixedQ
    · calc
        p + q = reflect q + q := by rw [exchanged]
        _ = a + b := by dsimp [reflect]; abel
    · exfalso
      apply hpq
      ext i
      have h₁ := congrArg (fun t : Plane => t i) fixedP
      have h₂ := congrArg (fun t : Plane => t i) fixedQ
      change a i + b i - p i = p i at h₁
      change a i + b i - q i = q i at h₂
      linarith
  · calc
      p + q = p + reflect p := by rw [exchanged]
      _ = a + b := by dsimp [reflect]; abel

/-- Three shared unit-neighbor pairs force the two proposed vertices v,z to coincide. -/
public theorem no_rectangle {a b x u v w z : Plane} (hab : dist a b = 1)
    (hax : x ≠ a) (hbx : x ≠ b) (huv : u ≠ v) (hwz : w ≠ z) (hvz : v ≠ z)
    (haw : a ≠ w) (hbu : b ≠ u) (hau : dist a u = 1) (hav : dist a v = 1)
    (hbw : dist b w = 1) (hbz : dist b z = 1) (hxu : dist x u = 1)
    (hxv : dist x v = 1) (hxw : dist x w = 1) (hxz : dist x z = 1)
    (huw : dist u w = 1) : False := by
  have h₁ := rhombus_sum hax.symm huv hau hav hxu hxv
  have h₂ := rhombus_sum hbx.symm hwz hbw hbz hxw hxz
  have h₃ := rhombus_sum hbu haw (by rwa [dist_comm] : dist b a = 1) hbw
    (by rwa [dist_comm] : dist u a = 1) huw
  apply hvz
  calc
    v = (u+v) + (a+w) - a - u - w := by abel
    _ = (a+x) + (b+u) - a - u - w := by rw [h₁, h₃]
    _ = (b+x) - w := by abel
    _ = z := by rw [← h₂]; abel

end LeapsInBounds.Proofs.U11
