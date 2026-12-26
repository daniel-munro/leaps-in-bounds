module

public import LeapsInBounds.Statements.CoveringCode
import Mathlib.Algebra.BigOperators.Fin

/-!
# The radius-one sphere-covering bound over any alphabet

Every word within Hamming distance one of a center `c` is either `c` or
`c` with one coordinate changed to one of the `q - 1` other symbols, so a
radius-one ball in `{0, …, q - 1}ⁿ` has at most `1 + n (q - 1)` words. The
balls around the words of a radius-one covering `C` cover all `qⁿ` words, so
`qⁿ ≤ |C| (1 + n (q - 1))`, with no linearity assumption on `C`.

This generalizes `BinaryCoveringRadiusOne.sphere_covering` (`q = 2`) and the
radius-one case of `TernaryCoveringSphere.sphere_covering` (`q = 3`) to every
alphabet size. When a perfect Hamming code exists, the bound is exact.
-/

namespace LeapsInBounds.Proofs.QaryCoveringRadiusOne

open LeapsInBounds.CoveringCode Finset

/-- The words within distance one of `c`: `c` itself and the words that
change one coordinate of `c` to another symbol. -/
private def nearby {q n : ℕ} (c : Fin n → Fin q) : Finset (Fin n → Fin q) :=
  insert c (univ.biUnion fun i =>
    ((univ : Finset (Fin q)).erase (c i)).image fun a => Function.update c i a)

private theorem card_nearby {q n : ℕ} (c : Fin n → Fin q) :
    (nearby c).card ≤ 1 + n * (q - 1) := by
  have hi : ∀ i : Fin n,
      (((univ : Finset (Fin q)).erase (c i)).image fun a => Function.update c i a).card ≤
        q - 1 := by
    intro i
    refine card_image_le.trans ?_
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hu := (card_biUnion_le (s := univ) (t := fun i =>
    ((univ : Finset (Fin q)).erase (c i)).image fun a => Function.update c i a)).trans
      (sum_le_sum fun i _ => hi i)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hu
  have hins := card_insert_le c (univ.biUnion fun i =>
    ((univ : Finset (Fin q)).erase (c i)).image fun a => Function.update c i a)
  unfold nearby
  omega

private theorem mem_nearby {q n : ℕ} (x c : Fin n → Fin q) (hd : hammingDist x c ≤ 1) :
    x ∈ nearby c := by
  by_cases h : ∀ i, x i = c i
  · rw [funext h]
    exact mem_insert_self _ _
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp h
    refine mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr
      ⟨x i, mem_erase.mpr ⟨hi, mem_univ _⟩, funext fun j => ?_⟩⟩)
    by_cases hj : j = i
    · subst j
      simp
    · have agree : x j = c j := by
        by_contra hne
        exact hj (Finset.card_le_one.mp hd j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      simpa [Function.update_apply, hj] using agree.symm

/-- The radius-one sphere-covering bound: `qⁿ ≤ |C| (1 + n (q - 1))` for every
`q`-ary code `C` of length `n` and covering radius at most one. -/
public theorem sphere_covering {q n : ℕ} (C : Finset (Fin n → Fin q))
    (hC : IsCovering 1 C) : q ^ n ≤ C.card * (1 + n * (q - 1)) := by
  have hcover : (univ : Finset (Fin n → Fin q)) ⊆ C.biUnion nearby := by
    intro x _
    obtain ⟨c, hc, hd⟩ := hC x
    exact mem_biUnion.mpr ⟨c, hc, mem_nearby x c hd⟩
  calc q ^ n = (univ : Finset (Fin n → Fin q)).card := by simp
    _ ≤ (C.biUnion nearby).card := card_le_card hcover
    _ ≤ ∑ c ∈ C, (nearby c).card := card_biUnion_le
    _ ≤ ∑ _c ∈ C, (1 + n * (q - 1)) := sum_le_sum fun c _ => card_nearby c
    _ = C.card * (1 + n * (q - 1)) := by rw [sum_const, smul_eq_mul]

end LeapsInBounds.Proofs.QaryCoveringRadiusOne
