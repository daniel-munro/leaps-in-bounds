module
public import LeapsInBounds.Proofs.TripleSix.Glue
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.SuccPred

@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


open LeapsInBounds.CoveringDesign

/-- Specialize the point-deletion argument of CoveringDesignLift to the
link of one vertex. We need its degree before summing over all points. -/
theorem nine_at {B : Family} (h : IsCovering 13 6 3 B) (x : Point) : 9 ≤ degree B x := by
  let drop (b : Block) := univ.filter fun j : Fin 12 => x.succAbove j ∈ b
  have imageOf (b : Block) : (drop b).image x.succAbove = b.erase x := by
    ext y
    constructor
    · intro hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact mem_erase.mpr ⟨x.succAbove_ne j,(mem_filter.mp hj).2⟩
    · intro hy
      obtain ⟨ne,hb⟩ := mem_erase.mp hy
      obtain ⟨j,eq⟩ := Fin.exists_succAbove_eq ne
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ j,eq.symm ▸ hb⟩,eq⟩
  refine (CoveringDesignMoments.lower_12_5_2 ((fan B x).image drop) ⟨?_,?_⟩).trans card_image_le
  · intro c hc
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
    obtain ⟨mem,hit⟩ := mem_filter.mp hb
    have e := congrArg card (imageOf b)
    rw [card_image_of_injective _ Fin.succAbove_right_injective,
      card_erase_of_mem hit,h.1 b mem] at e
    exact e
  · intro T ht
    have miss : x ∉ T.image x.succAbove := by
      intro hx
      obtain ⟨i,_,e⟩ := mem_image.mp hx
      exact x.succAbove_ne i e
    obtain ⟨b,hb,inc⟩ := h.2 (insert x (T.image x.succAbove))
      (by rw [card_insert_of_notMem miss,card_image_of_injective _
        Fin.succAbove_right_injective,ht])
    have hit : x ∈ b := inc (mem_insert_self _ _)
    refine ⟨drop b,mem_image_of_mem _ (show b ∈ fan B x from mem_filter.mpr ⟨hb,hit⟩),?_⟩
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,inc (mem_insert_of_mem (mem_image_of_mem _ hj))⟩

def high (B : Family) := univ.filter fun x => degree B x ≠ 9

theorem high_card {B : Family} (h : IsCovering 13 6 3 B) (card : B.card = 20) :
    (high B).card ≤ 3 := by
  have eq : ∑ x : Point, degree B x = 120 := by
    simp only [degree,fan,card_filter]
    rw [sum_comm]
    have col (b : Block) (hb : b ∈ B) :
        ∑ x : Point, (if x ∈ b then 1 else 0 : ℕ) = 6 := by
      rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (subset_univ b),h.1 b hb]
    rw [sum_congr rfl col,sum_const,smul_eq_mul,card]
  have ge (x : Point) (_ : x ∈ univ) :
      (9 : ℕ) + (if degree B x ≠ 9 then 1 else 0) ≤ degree B x := by
    have d := nine_at h x
    split <;> omega
  have p := sum_le_sum (s := univ) ge
  rw [eq,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← card_filter] at p
  unfold high
  omega

theorem exists_nine {B : Family} (few : (high B).card ≤ 3) : ∃ x, degree B x = 9 := by
  by_contra! q
  have e : high B = univ := filter_true_of_mem (fun x _ => q x)
  rw [e,card_univ,Fintype.card_fin] at few
  omega

def lowMask {B x D} (A : Star B x D) :=
  recordBits (fun j => decide (degree B (A.pt (twelve j)) = 9)) 12

theorem is_low {B x D} (A : Star B x D) (j : Fin 12) :
    (lowMask A).testBit j.val = true ↔ degree B (A.pt j) = 9 := by
  rw [lowMask,recordBits_eq,show twelve j.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]
  simp [j.isLt]

theorem many_low {B x D} (A : Star B x D) (few : (high B).card ≤ 3) :
    9 ≤ countTo (lowMask A) 12 := by
  let U := univ.filter fun j : Fin 12 => degree B (A.pt j) ≠ 9
  have h : U.image A.pt ⊆ high B := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  have p := (card_le_card h).trans few
  rw [card_image_of_injective _ A.inj] at p
  have e := card_filter_add_card_filter_not (s := univ)
    (fun j : Fin 12 => degree B (A.pt j) = 9)
  rw [card_univ,Fintype.card_fin] at e
  rw [countTo_sum,← Fin.sum_univ_eq_sum_range]
  simp only [is_low]
  rw [← card_filter]
  unfold U at p
  simp only [Ne] at p
  omega
