module
public import LeapsInBounds.Proofs.CoveringDesignSeven.Charge
public import LeapsInBounds.Proofs.CoveringDesignSeven.Cases

/-!
# Fourteen blocks on twice as many points as the block size

At either block size, a putative covering has point degrees seven.
For a pair x,y in three blocks, a duplicate of y in the link at x
must strictly contain x in the link at y. Counting these ordered
incidences in the two directions contradicts the local inequality.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignSeven
open Finset LeapsInBounds.CoveringDesign CoveringDesignCounts CoveringDesignLinks CoveringDesignLift

variable {v k : ℕ} {B : Finset (Finset (Fin v))}

structure Regular (B : Finset (Finset (Fin v))) (k : ℕ) : Prop where
  cov : IsCovering v k 3 B
  size : B.card ≤ 14
  eq : v = 2*k
  param : k = 6 ∨ k = 7
  seven : ∀ x, deg B x = 7
  pairs : Pairs B 3

theorem regular (hb : IsCovering v k 3 B) (small : B.card ≤ 14)
    (eq : v = 2*k) (param : k = 6 ∨ k = 7) : Regular B k := by
  have hp := pairs_three (p := 3) hb (by omega)
  have low := point_min (r := 7) hb hp (by omega)
  refine ⟨hb,small,eq,param,?_,hp⟩
  intro x
  have := point_max hb low x
  have := low x
  rcases param with rfl|rfl <;> omega

variable (r : Regular B k)

noncomputable def rowAt (r : Regular B k) (x : Fin v) (i : I) : Finset (Fin v) :=
  ((equivFinOfCardEq (s := rows B x) (r.seven x)).symm i).val

noncomputable def col (r : Regular B k) (x y : Fin v) : Col := univ.filter (fun i => y ∈ rowAt r x i)

@[simp] theorem col_mem {x y : Fin v} {i : I} : i ∈ col r x y ↔ y ∈ rowAt r x i := by
  simp [col]

theorem row_mem (x : Fin v) (i : I) : rowAt r x i ∈ rows B x :=
  ((equivFinOfCardEq (s := rows B x) (r.seven x)).symm i).property

theorem onto {x : Fin v} {a} (ha : a ∈ rows B x) : ∃ i, rowAt r x i = a := by
  let e := equivFinOfCardEq (s := rows B x) (r.seven x)
  exact ⟨e ⟨a,ha⟩,congrArg Subtype.val (e.symm_apply_apply ⟨a,ha⟩)⟩

theorem row_image (x y : Fin v) : (col r x y).image (rowAt r x) = rows (rows B x) y := by
  ext a
  constructor
  · intro ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_rows.mpr ⟨row_mem r x i,(col_mem r).mp hi⟩
  · intro ha
    obtain ⟨h,hy⟩ := mem_rows.mp ha
    obtain ⟨i,rfl⟩ := onto r h
    exact mem_image.mpr ⟨i,(col_mem r).mpr hy,rfl⟩

theorem col_size (x y : Fin v) : (col r x y).card = mult B x y := by
  have inj : Function.Injective (rowAt r x) :=
    Subtype.val_injective.comp (equivFinOfCardEq (s := rows B x) (r.seven x)).symm.injective
  rw [← card_image_of_injective _ inj,row_image]
  rfl

theorem link (x : Fin v) : Link (univ.erase x) (col r x) (k-1) := by
  have := r.eq
  have := r.param
  refine ⟨by omega,by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega,
    fun y hy => (col_size r x y).symm ▸ r.pairs x y (mem_erase.mp hy).1,?_,?_⟩
  · intro y hy z hz
    have ne := (mem_erase.mp hy).1
    by_cases same : z = y
    · rw [same,inter_self]
      exact card_pos.mp (by rw [col_size]; have := r.pairs x y ne; omega)
    obtain ⟨a,ha⟩ := card_pos.mp (triple r.cov ne (mem_erase.mpr ⟨same,hz⟩))
    obtain ⟨h,hz'⟩ := mem_rows.mp ha
    obtain ⟨h,hy'⟩ := mem_rows.mp h
    obtain ⟨i,rfl⟩ := onto r h
    exact ⟨i,mem_inter.mpr ⟨(col_mem r).mpr hy',(col_mem r).mpr hz'⟩⟩
  · intro i
    obtain ⟨h,hx⟩ := mem_rows.mp (row_mem r x i)
    rw [show ((univ.erase x).filter fun y => i ∈ col r x y) = (rowAt r x i).erase x by
      ext; simp,card_erase_of_mem hx,r.cov.1 _ h]

theorem intersection (B : Finset (Finset (Fin v))) (x y : Fin v) :
    rows B x ∩ rows B y = rows (rows B x) y := by ext; simp; tauto

theorem transfer {x y z : Fin v} (three : (col r x y).card = 3)
    (dup : col r x z = col r x y) :
    4 ≤ (col r y z).card ∧ col r y x ⊆ col r y z := by
  have eq := congrArg (Finset.image (rowAt r x)) dup
  rw [row_image,row_image,← intersection,← intersection] at eq
  have sub : col r y x ⊆ col r y z := by
    intro i hi
    obtain ⟨hb,hy⟩ := mem_rows.mp (row_mem r y i)
    have h : rowAt r y i ∈ rows B x ∩ rows B y :=
      mem_inter.mpr ⟨mem_rows.mpr ⟨hb,(col_mem r).mp hi⟩,row_mem r y i⟩
    rw [← eq] at h
    exact (col_mem r).mpr (mem_rows.mp (mem_inter.mp h).2).2
  refine ⟨?_,sub⟩
  let X := rows B x
  let Y := rows B y
  let Z := rows B z
  have sx : X.card = 7 := r.seven x
  have sy : Y.card = 7 := r.seven y
  have sz : Z.card = 7 := r.seven z
  have xy : (X ∩ Y).card = 3 := by
    rw [col_size] at three
    unfold X Y; rw [intersection]; exact three
  have yz : (Y ∩ Z).card = (col r y z).card := by
    unfold Y Z; rw [intersection,col_size]; rfl
  have cover : (X ∪ Y) ∩ Z = Y ∩ Z := by
    rw [union_inter_distrib_right,union_eq_right]
    intro a ha
    exact mem_inter.mpr ⟨(mem_inter.mp (eq ▸ ha : a ∈ rows B x ∩ rows B y)).2,(mem_inter.mp ha).2⟩
  have bound : (X ∪ Y ∪ Z).card ≤ 14 :=
    (card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
      (filter_subset _ _))).trans r.size
  have t := card_union_add_card_inter X Y
  have u := card_union_add_card_inter (X ∪ Y) Z
  rw [cover,yz] at u
  omega

noncomputable def plus (r : Regular B k) (x y : Fin v) :=
  if y ∈ light (univ.erase x) (col r x) then copies (univ.erase x) (col r x) y else 0

noncomputable def minus (r : Regular B k) (x y : Fin v) :=
  if y ∈ light (univ.erase x) (col r x) then above (univ.erase x) (col r x) y else 0

theorem reverse (x y : Fin v) : plus r x y ≤ minus r y x := by
  unfold plus minus
  split
  · rename_i hy
    obtain ⟨ne,three⟩ := mem_filter.mp hy
    have ny := (mem_erase.mp ne).1
    have mx : x ∈ light (univ.erase y) (col r y) := by
      rw [col_size] at three
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ny.symm,mem_univ _⟩,
        by rw [col_size,CoveringDesignCounts.symm,three]⟩
    rw [ite_eq_left mx]
    apply card_le_card
    intro z hz
    obtain ⟨hz,dup⟩ := mem_filter.mp hz
    obtain ⟨large,sub⟩ := transfer r three dup
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hz).1,mem_univ _⟩,
      by omega⟩,sub⟩
  · exact Nat.zero_le _

theorem impossible (r : Regular B k) : False := by
  have local_gain (x : Fin v) (_ : x ∈ univ) :
      (∑ y, minus r x y) < ∑ y, plus r x y := by
    unfold minus plus
    rw [← sum_filter,← sum_filter,filter_mem_eq_inter,univ_inter]
    apply gain (link r x)
    apply classify
    · intro a ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hy).2
    · intro a ha b hb
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
      exact (link r x).meet _ (mem_filter.mp hy).1 _ (mem_filter.mp hz).1
  have pos : 0 < v := by have := r.eq; have := r.param; omega
  have lt := sum_lt_sum_of_nonempty (show (univ : Finset (Fin v)).Nonempty from
    ⟨⟨0,pos⟩,mem_univ _⟩) local_gain
  rw [sum_comm] at lt
  exact lt.not_ge (sum_le_sum fun x _ => sum_le_sum fun y _ => reverse r x y)

theorem lower_14_7_3 : LowerBound 14 7 3 15 := by
  intro B hc
  by_contra! small
  exact impossible (regular hc (by omega) rfl (.inr rfl))

theorem lower_15_8_4 : LowerBound 15 8 4 29 := pointDeletion lower_14_7_3

end LeapsInBounds.Proofs.CoveringDesignSeven
