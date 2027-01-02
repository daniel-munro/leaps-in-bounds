import LeapsInBounds.Proofs.Fringe.Extend

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


namespace Extension

theorem impossible_full {B : Family} (h : Valid B) (sz : B.card = 43) : False := by
  let e : Fin 43 ≃ ↥B := (Fintype.equivFinOfCardEq (by simpa using sz)).symm
  let C : Matrix (Fin 43) (Fin 43) ℚ :=
    Matrix.of fun i j => if j ∈ (e i).val then 1 else 0
  apply CagePlaneSix.no_plane_matrix C
  ext i j
  have f (x : Point) : C i x * C j x = if x ∈ (e i).val ∩ (e j).val then 1 else 0 := by
    simp [C]
    split_ifs <;> grind
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply,f,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr (subset_univ _),Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,Matrix.of_apply,smul_eq_mul]
  by_cases h0 : i = j
  · subst j
    rw [inter_self,h.size _ (e i).property]
    norm_num
  · have ne : (e i).val ≠ (e j).val := fun u => h0 (e.injective (Subtype.ext u))
    rw [h.meet _ (e i).property _ (e j).property ne]
    simp [h0]

theorem impossible {B : Family} (h : Valid B) (lo : 38 ≤ B.card)
    (hi : B.card ≤ 43) : False := by
  induction n : 43 - B.card using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    by_cases e : B.card = 43
    · exact impossible_full h e
    obtain ⟨C,u,v⟩ := extend h lo (by omega)
    exact ih (43-C.card) (by omega) u (by omega) (by omega) rfl

theorem impossible_rows {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (na : Fintype.card α = 38) (nb : Fintype.card β = 43)
    (A : α → Finset β)
    (large : ∀ i, (A i).card = 7) (linear : ∀ i j, i ≠ j → (A i ∩ A j).card = 1) :
    False := by
  let e : β ≃ Fin 43 := Fintype.equivFinOfCardEq nb
  let f : α → Block := fun i => (A i).map e.toEmbedding
  have size (i : α) : (f i).card = 7 := by simpa [f] using large i
  have meet (i j : α) (ne : i ≠ j) : (f i ∩ f j).card = 1 := by
    unfold f
    rw [← map_inter,card_map,linear i j ne]
  have inj : Function.Injective f := by
    intro i j h
    by_contra ne
    have u := meet i j ne
    rw [h,inter_self,size] at u
    contradiction
  let B := univ.image f
  have c : B.card = 38 := by rw [show B = univ.image f from rfl,card_image_of_injective _ inj,
    card_univ,na]
  apply impossible (B := B) _ (by omega) (by omega)
  constructor
  · intro b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact size _
  · intro b hb b' hb' d
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb'
    exact meet _ _ (fun he => d (congrArg _ he))

end Extension
