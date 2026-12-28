import LeapsInBounds.Proofs.C1584.Fifth

open Finset
open LeapsInBounds.Proofs.CoveringDesignSeven (I Col decode)
namespace C1584.LowCode

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

/-- The seven lines in the coordinate system of Packed.representatives. -/
def lines : List Col := [7,25,42,52,76,82,97].map decode

lemma low_traces : ∀ k : Fin 6, k ≠ 4 → ∀ a ∈ Packed.cols k,
    a.card = 3 → a ∈ lines := by decide +kernel

lemma meet_lines : ∀ a ∈ lines, ∀ b ∈ lines,
    (a ∩ b).card = 1 ∨ (a ∩ b).card = 3 := by decide +kernel

variable {x y z t : Label} {X : Design}

/-- A support in a finite enumeration of the rows. -/
def support {n : ℕ} (R : Fin n → Block) (p : Label) :=
  univ.filter fun i => p ∈ R i

lemma image_support {n : ℕ} {R : Fin n → Block} (im : univ.image R = X)
    (p : Label) : (support R p).image R = through X {p} := by
  ext b
  rw [← im]
  simp only [support,through,mem_filter,mem_image,mem_univ,true_and,singleton_subset_iff]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨⟨i,rfl⟩,h⟩
  · rintro ⟨⟨i,rfl⟩,h⟩
    exact ⟨i,h,rfl⟩

end C1584.LowCode
