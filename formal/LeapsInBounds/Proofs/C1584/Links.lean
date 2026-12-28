module

public import LeapsInBounds.Proofs.C1584.Incidence
public import LeapsInBounds.Proofs.CoveringDesignSeven
public import Mathlib.Data.Finset.Sort

/-! The point link and the earlier lower bound on C(14,7,3). -/
@[expose] public section
open Finset LeapsInBounds.CoveringDesign
namespace C1584

def restrictRow {n : ℕ} (e : Fin n ↪ Label) (b : Block) : Finset (Fin n) :=
  univ.filter (fun i => e i ∈ b)

theorem restrictMap {n : ℕ} {e : Fin n ↪ Label} {S : Block}
    (he : univ.map e = univ \ S) (b : Block) :
    (restrictRow e b).map e = b \ S := by
  change (univ.filter ((fun i => i ∈ b) ∘ e)).map e = _
  rw [← filter_map, he]
  ext i
  simp [and_comm]

theorem avoid {n : ℕ} {e : Fin n ↪ Label} {S : Block}
    (he : univ.map e = univ \ S) {i : Label} (hi : i ∈ S) (T : Finset (Fin n)) :
    i ∉ T.map e := by
  intro hit
  have h := map_subset_map.mpr (subset_univ T) hit
  rw [he] at h
  exact (mem_sdiff.mp h).2 hi

/-- Lifting a triple covering bound after deleting S from the blocks at x. -/
theorem linkBound {B : Design} (h : IsCovering 15 8 4 B) (x : Label)
    (S : Block) (hx : x ∈ S) (common : ∀ b ∈ through B {x}, S ⊆ b)
    {n k m : ℕ} (hn : (univ \ S).card = n) (hk : 8 - S.card = k)
    (lb : LowerBound n k 3 m) : m ≤ degree B x := by
  let e := ((univ \ S).orderEmbOfFin hn).toEmbedding
  have he : univ.map e = univ \ S := map_orderEmbOfFin_univ _ hn
  let F := (through B {x}).image (restrictRow e)
  have hc : IsCovering n k 3 F := by
    constructor
    · intro r hr
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
      rw [← card_map (f := e), restrictMap he, card_sdiff_of_subset (common b hb),
          h.1 b (mem_filter.mp hb).1, hk]
    · intro T hT
      have eq : (insert x (T.map e)).card = 4 := by
        rw [card_insert_of_notMem (avoid he hx T), card_map, hT]
      obtain ⟨b,hb,hsub⟩ := h.2 _ eq
      refine ⟨restrictRow e b, mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, ?_⟩, rfl⟩, ?_⟩
      · exact singleton_subset_iff.mpr (hsub (mem_insert_self ..))
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _, hsub (mem_insert_of_mem (mem_map.mpr ⟨i, hi, rfl⟩))⟩
  exact (lb F hc).trans card_image_le

theorem atLeast15 {B : Design} (h : IsCovering 15 8 4 B)
    (x : Label) : 15 ≤ degree B x := by
  apply linkBound h x {x} (mem_singleton_self x) (fun _ hb => (mem_filter.mp hb).2) _ _
    LeapsInBounds.Proofs.CoveringDesignSeven.lower_14_7_3
  · rw [card_sdiff_of_subset (subset_univ _)]; simp
  · simp

theorem lower29 : LowerBound 15 8 4 29 :=
  LeapsInBounds.Proofs.CoveringDesignSeven.lower_15_8_4

end C1584
