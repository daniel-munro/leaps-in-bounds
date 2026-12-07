module

public import LeapsInBounds.Proofs.StampFoldingCount
import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Upper bound for eight-stamp foldings

Build lists of stamp levels in label order, keeping a prefix only if its
levels are distinct and the new crease crosses no earlier crease on its
edge. Every genuine folding follows a surviving branch, and its levels
determine the stack order. Count the survivors in the kernel.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.StampFoldingEight

open Folding StampFoldingCount

/-- A new level is unused and puts its crease on the same edge as only
noncrossing earlier creases. When the prefix is empty the crease test is
vacuous. -/
private def extendable (partialLevels : List ℕ) (h : ℕ) : Bool :=
  !(partialLevels.contains h) &&
    (List.range (partialLevels.length - 1)).all fun j =>
      (partialLevels.length - 1) % 2 != j % 2 ||
        !crossb (partialLevels.getD (partialLevels.length - 1) 0) h
          (partialLevels.getD j 0) (partialLevels.getD (j + 1) 0)

/-- Search with a given number of levels still to place. -/
private def completions (width : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, partialLevels => [partialLevels]
  | k + 1, partialLevels =>
    ((List.range width).filter (extendable partialLevels)).flatMap fun h =>
      completions width k (partialLevels ++ [h])

/-- All endpoints in a prefix retain their indices in the full list, so a
valid full list passes the next extension check. -/
private theorem extendable_of_ok {partialLevels suffix : List ℕ} {h : ℕ}
    (hnodup : (partialLevels ++ h :: suffix).Nodup) (hok : ok (partialLevels ++ h :: suffix) = true) :
    extendable partialLevels h = true := by
  have hfresh : h ∉ partialLevels := by
    intro hm
    exact ((List.nodup_append.mp hnodup).2.2 h hm h (by simp)) rfl
  simp only [extendable, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨by simpa using hfresh, ?_⟩
  intro j hj
  let i := partialLevels.length - 1
  have hi : i < (partialLevels ++ h :: suffix).length - 1 := by
    simp [i]
    omega
  have hj' : j < (partialLevels ++ h :: suffix).length - 1 := by
    simp
    omega
  have ih : i < partialLevels.length := by
    dsimp [i]
    omega
  have j1h : j + 1 < partialLevels.length := by omega
  have jh : j < partialLevels.length := by omega
  have hi1 : i + 1 = partialLevels.length := by
    dsimp [i]
    omega
  simp only [ok, List.all_eq_true, List.mem_range] at hok
  have hp := hok i hi j hj'
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left ih,
      List.getElem?_append_left jh, List.getElem?_append_left j1h, hi1,
      List.getElem?_append_right (Nat.le_refl partialLevels.length), Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some, i] using hp

private theorem mem_completions (width : ℕ) (partialLevels suffix : List ℕ)
    (hmem : ∀ x ∈ partialLevels ++ suffix, x ∈ List.range width)
    (hnodup : (partialLevels ++ suffix).Nodup) (hok : ok (partialLevels ++ suffix) = true) :
    partialLevels ++ suffix ∈ completions width suffix.length partialLevels := by
  induction suffix generalizing partialLevels with
  | nil => simp [completions]
  | cons h suffix ih =>
    simp only [List.length_cons, completions, List.mem_flatMap, List.mem_filter]
    refine ⟨h, ⟨hmem h (List.mem_append_right _ List.mem_cons_self),
      extendable_of_ok hnodup hok⟩, ?_⟩
    have heq : (partialLevels ++ [h]) ++ suffix = partialLevels ++ h :: suffix := by simp
    simpa only [heq] using
      ih (partialLevels ++ [h]) (by simpa only [heq] using hmem)
        (by simpa only [heq] using hnodup) (by simpa only [heq] using hok)

private theorem levels_mem_completions {n : ℕ} {ℓ : Fin 1 × Fin n ≃ Fin (1 * n)}
    (h : IsFolding ℓ) : levels ℓ ∈ completions n n [] := by
  have hp := levels_perm ℓ
  have hlen : (levels ℓ).length = n := by simp [levels]
  simpa only [List.nil_append, hlen] using mem_completions n [] (levels ℓ)
    (fun _ hx => hp.subset (by simpa only [List.nil_append] using hx))
    (by simpa only [List.nil_append] using hp.nodup_iff.mpr List.nodup_range)
    (by simpa only [List.nil_append] using ok_levels h)

private theorem upper_of_completions (n N : ℕ) (hN : (completions n n []).length ≤ N) :
    StampUpperBound n N := by
  unfold StampUpperBound UpperBound count
  let S : Finset (List ℕ) := (completions n n []).toFinset
  let f : {ℓ : Fin 1 × Fin n ≃ Fin (1 * n) // IsFolding ℓ} → S := fun ℓ =>
    ⟨levels ℓ.1, List.mem_toFinset.mpr (levels_mem_completions ℓ.2)⟩
  have hf : Function.Injective f := by
    intro ℓ ℓ' h
    exact Subtype.ext (levels_injective (congrArg Subtype.val h))
  calc Nat.card {ℓ : Fin 1 × Fin n ≃ Fin (1 * n) // IsFolding ℓ}
      ≤ Nat.card S := Nat.card_le_card_of_injective f hf
    _ = S.card := Nat.card_eq_finsetCard S
    _ ≤ (completions n n []).length := List.toFinset_card_le _
    _ ≤ N := hN

/-- Count the same branches without allocating completed lists. -/
private def completionCount (width : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | k + 1, partialLevels =>
    (((List.range width).filter (extendable partialLevels)).map fun h =>
      completionCount width k (partialLevels ++ [h])).sum

private theorem length_completions (width k : ℕ) (partialLevels : List ℕ) :
    (completions width k partialLevels).length = completionCount width k partialLevels := by
  induction k generalizing partialLevels with
  | zero => rfl
  | succ k ih => simp only [completions, completionCount, List.length_flatMap, ih]

-- Split at the first height to keep each kernel reduction small.
private theorem count_first_0 : completionCount 8 7 [0] = 174 := by decide +kernel

private theorem count_first_1 : completionCount 8 7 [1] = 174 := by decide +kernel

private theorem count_first_2 : completionCount 8 7 [2] = 174 := by decide +kernel

private theorem count_first_3 : completionCount 8 7 [3] = 174 := by decide +kernel

private theorem count_first_4 : completionCount 8 7 [4] = 174 := by decide +kernel

private theorem count_first_5 : completionCount 8 7 [5] = 174 := by decide +kernel

private theorem count_first_6 : completionCount 8 7 [6] = 174 := by decide +kernel

private theorem count_first_7 : completionCount 8 7 [7] = 174 := by decide +kernel

private theorem count_eight : (completions 8 8 []).length = 1392 := by
  rw [length_completions]
  change [completionCount 8 7 [0], completionCount 8 7 [1], completionCount 8 7 [2],
    completionCount 8 7 [3], completionCount 8 7 [4], completionCount 8 7 [5],
    completionCount 8 7 [6], completionCount 8 7 [7]].sum = 1392
  simp only [count_first_0, count_first_1, count_first_2, count_first_3,
    count_first_4, count_first_5, count_first_6, count_first_7]
  rfl

/-- A strip of eight stamps has at most 1392 distinct stack orders. -/
theorem upper_eight : StampUpperBound 8 1392 :=
  upper_of_completions 8 1392 (le_of_eq count_eight)

end LeapsInBounds.Proofs.StampFoldingEight
