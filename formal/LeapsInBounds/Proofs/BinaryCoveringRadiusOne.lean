module

public import LeapsInBounds.Statements.CoveringCode
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! A radius-one binary covering gives a surjection onto the cube from
the centers paired with either no change or a single coordinate to flip. -/

namespace LeapsInBounds.Proofs.BinaryCoveringRadiusOne

open LeapsInBounds.CoveringCode

private def received {n : ℕ} (c : Fin n → Fin 2) : Option (Fin n) → Fin n → Fin 2
  | none => c
  | some i => fun j => if j = i then (if c j = 0 then 1 else 0) else c j

private theorem received_of_dist {n : ℕ} (x c : Fin n → Fin 2)
    (hd : hammingDist x c ≤ 1) : ∃ e, received c e = x := by
  by_cases h : ∀ i, x i = c i
  · exact ⟨none, (funext h).symm⟩
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp h
    refine ⟨some i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      have flip : ∀ a b : Fin 2, a ≠ b → (if b = 0 then 1 else 0) = a := by decide
      simpa [received] using flip (x i) (c i) hi
    · have agree : x j = c j := by
        by_contra hne
        exact hj (Finset.card_le_one.mp hd j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      simpa [received, hj] using agree.symm

/-- Counting centers with their possible single-bit errors gives the binary
sphere-covering bound in radius one, without a linearity assumption. -/
public theorem sphere_covering {n : ℕ} (C : Finset (Fin n → Fin 2))
    (hC : IsCovering 1 C) : 2 ^ n ≤ C.card * (n + 1) := by
  let f : C × Option (Fin n) → (Fin n → Fin 2) := fun p => received p.1.val p.2
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨c, hc, hd⟩ := hC x
    obtain ⟨e, he⟩ := received_of_dist x c hd
    exact ⟨(⟨c, hc⟩, e), he⟩
  simpa [Fintype.card_pi] using Fintype.card_le_of_surjective f onto

/-- At least sixteen radius-one balls are needed to cover the binary 7-cube. -/
public theorem lower_seven : LowerBound 2 7 1 16 := by
  intro C hC
  have h := sphere_covering C hC
  omega

end LeapsInBounds.Proofs.BinaryCoveringRadiusOne
