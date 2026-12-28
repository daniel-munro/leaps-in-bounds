module
public import LeapsInBounds.Proofs.C1584.Align

/-! Apply the classification directly to the rows shared by two points. -/
@[expose] public section
namespace C1584.Packed
open Finset LeapsInBounds.Proofs.CoveringDesignSeven

def column (r : I → Block) (i : Label) : Col := univ.filter fun j => i ∈ r j

@[simp] theorem mem_column {r : I → Block} {i : Label} {j : I} :
    j ∈ column r i ↔ i ∈ r j := by simp [column]

theorem colSize {r : I → Block} {A : Design} (inj : Function.Injective r)
    (img : univ.image r = A) (i : Label) : (column r i).card = degree A i := by
  rw [← card_image_of_injective _ inj]
  have eq : (column r i).image r = through A {i} := by
    ext a
    rw [← img]
    simp [through]
    constructor
    · rintro ⟨j,h,rfl⟩
      exact ⟨⟨j,rfl⟩,h⟩
    · rintro ⟨⟨j,rfl⟩,h⟩
      exact ⟨j,h,rfl⟩
  rw [eq]

theorem mapColumn (r : I → Block) (e : I ≃ I) (i : Label) :
    (column r i).map e.toEmbedding = column (r ∘ e.symm) i := by
  ext j
  simp

theorem markedClass {x y : Label} {X : Design} (l : C1584.Link x X) (xy : x ≠ y)
    (d : degree X y = 7) :
    ∃ (j : Fin 6) (r : I → Block), Function.Injective r ∧
      univ.image r = through X {y} ∧
      (field x y).val.map (column r) = ↑(cols j) := by
  let A := through X {y}
  let E := (equivFinOfCardEq (show A.card = 7 from d)).symm
  let r : I → Block := fun i => (E i).val
  have inj : Function.Injective r := Subtype.val_injective.comp E.injective
  have im : univ.image r = A := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact (E i).property
    · intro ha
      obtain ⟨i,hi⟩ := E.surjective ⟨a,ha⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  have h : Seven (field x y) (column r) 6 := by
    refine ⟨.inr rfl,fieldCard xy,?_,?_,?_⟩
    · intro i hi
      rw [colSize inj im]
      exact markedMin l xy hi
    · intro i hi j hj
      by_cases same : i = j
      · subst j
        rw [inter_self]
        exact card_pos.mp ((show 0 < 3 by decide).trans_le
          ((markedMin l xy hi).trans_eq (colSize inj im i).symm))
      obtain ⟨b,hb,bi,bj⟩ := markedPair l xy hi hj same
      obtain ⟨t,_,rfl⟩ := mem_image.mp (show b ∈ univ.image r by rw [im]; exact hb)
      exact ⟨t,mem_inter.mpr ⟨mem_column.mpr bi,mem_column.mpr bj⟩⟩
    · intro t
      simp only [mem_column,filter_mem_eq_inter]
      rw [inter_comm]
      exact sixInField l xy (E t).property
  obtain ⟨j,e,he⟩ := classifySeven h
  refine ⟨j,r ∘ e.symm,inj.comp e.symm.injective,?_,?_⟩
  · rw [← image_image,image_univ_of_surjective e.symm.surjective,im]
  · simp only [mapColumn] at he
    exact he

end C1584.Packed
