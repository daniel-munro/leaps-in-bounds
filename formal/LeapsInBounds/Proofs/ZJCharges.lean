import LeapsInBounds.Proofs.ZJSmall

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
namespace Span
set_option maxHeartbeats 5000000
set_option maxRecDepth 25000

variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}


def lineDeg (M : Large) (i : I) := (marked M univ i).card
def drift (d : ℕ) : ℤ := (d:ℤ)-12
def tall (d : ℕ) : ℤ := if 12<d then 1 else 0
def extraUnits (d : ℕ) : ℤ := (↑(d-13):ℤ)
def zeroAt (d : ℕ) : ℤ := if d=12 then 1 else 0

def total (M : Large) (f : ℕ → ℤ) := ∑ i, f (lineDeg M i)
def delta (M : Large) (X : F) := ∑ i ∈ X, drift (lineDeg M i)
def strong (M : Large) : Prop := 11 ≤ total M small + total M tall
instance (M : Large) : Decidable (strong M) := by unfold strong;infer_instance

structure Rich (M : Large) : Prop where
  given : Bounds
  cl : ClearRect M 5 5 univ univ
  big : 212 ≤ mass M univ univ

theorem flip_rich (h : Rich M) : Rich (flipBoard M) :=
  ⟨h.given,turn h.cl,by rw [mass_flip];exact h.big⟩

theorem delta_mass (M : Large) (X : F) :
    delta M X = mass M X univ - (X.card:ℤ)*12 := by
  simp only [delta,lineDeg,drift,as_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]

theorem surplus (h : Rich M) : 8 ≤ total M drift := by
  change 8 ≤ delta M univ
  rw [delta_mass,card_univ,Fintype.card_fin]
  have := h.big
  omega

theorem line_le (M : Large) (i : I) : lineDeg M i ≤ 17 :=
  (card_le_card (mk_sub M univ i)).trans_eq (by decide)

theorem paid (d : ℕ) (w : d ≤ 17) :
    13 * drift d + 2 * extraUnits d + negFee d ≤ (d:ℤ) * drift d := by
  interval_cases d <;> decide

theorem account (M : Large) :
    13 * total M drift + 2 * total M extraUnits + total M negFee ≤
      ∑ j, delta M (marked (flipBoard M) univ j) := by
  unfold total delta
  rw [left_sum (fun _ i => drift (lineDeg M i)) (flipBoard M) univ univ,
    mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [sum_const,nsmul_eq_mul]
  exact paid _ (line_le M i)

theorem empty_count (M : Large) :
    total M zeroAt + total M small + total M tall ≤ 17 := by
  have a (d : ℕ) : zeroAt d + small d + tall d ≤ 1 := by
    unfold zeroAt small tall
    split_ifs <;> omega
  unfold total
  rw [←sum_add_distrib,←sum_add_distrib]
  have e := sum_le_sum (s:=(univ : F)) (fun i _ => a (lineDeg M i))
  rw [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at e
  exact e.trans_eq (by decide)

theorem lower_charge (h : Rich M) :
    8 + total M small ≤ total M tall + total M extraUnits := by
  have a (i) (_ : i ∈ (univ : F)) :
      drift (lineDeg M i) + small (lineDeg M i) ≤
      tall (lineDeg M i) + extraUnits (lineDeg M i) := by
    unfold drift small tall extraUnits
    split_ifs <;> omega
  have e := sum_le_sum a
  rw [sum_add_distrib,sum_add_distrib] at e
  have := surplus h
  unfold total at *
  omega

/-- If the other side has at most six degree-12 lines, a line of
degree at least 13 cannot have excess sum six. -/
theorem sharpen (t : strong M)
    (e : 13 ≤ A.card) (r : ∀ B ⊆ A, 12 ≤ B.card → delta M B ≤ 6) :
    delta M A ≤ 5 := by
  have u := r A (Subset.refl _) (by omega)
  by_contra! bad
  have a (i) (hi : i ∈ A) : 1 ≤ zeroAt (lineDeg M i) + drift (lineDeg M i) := by
    have q := r (A.erase i) (erase_subset _ _) (by rw [card_erase_of_mem hi];omega)
    unfold delta at u bad q
    rw [←sum_erase_add _ _ hi] at bad
    unfold zeroAt drift at *
    split <;> omega
  have f := sum_le_sum a
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←delta] at f
  have j : ∑ i ∈ A, zeroAt (lineDeg M i) ≤ total M zeroAt :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by
      unfold zeroAt
      split <;> decide)
  have := empty_count M
  unfold strong at t
  omega

end Span

end LeapsInBounds.Proofs.EdgeNeighborhood
