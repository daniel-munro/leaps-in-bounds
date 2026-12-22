module

public import LeapsInBounds.Proofs.C1794.Moment

/-! Fourteen pairwise-intersecting triples on seven positions,
each position of degree six. The second moment is forced to be 420.
This gives doubled triples directly, without naming a Fano plane. -/
@[expose] public section
namespace C1794
open Finset
abbrev Ordinary := Fin 14
abbrev Pos := Fin 7
abbrev Trace := Finset Pos
abbrev Traces := Ordinary → Trace
def fibre (T : Traces) (r : Pos) := univ.filter fun i => r ∈ T i

structure Frame (T : Traces) : Prop where
  wt : ∀ i, (T i).card = 3
  freq : ∀ r, (fibre T r).card = 6
  meets : ∀ i j, 1 ≤ (T i ∩ T j).card

def val2 {α : Type} [DecidableEq α] {β : Type} [Fintype β] (f : β → Finset α) (i : β) :=
  ∑ j, (f i ∩ f j).card * (f i ∩ f j).card

namespace Frame
variable {T : Traces} (h : Frame T)
include h

theorem point_sum (i : Ordinary) : ∑ j, (T i ∩ T j).card = 18 := by
  have a := cross univ (T i) T (fibre T) (by intro p r; simp [fibre])
  simp only [inter_univ,h.freq,sum_const,h.wt] at a
  simp_rw [inter_comm (T i)]
  exact a

theorem row_sum (r : Pos) : ∑ s, (fibre T r ∩ fibre T s).card = 18 := by
  have a := cross univ (fibre T r) (fibre T) T (by intro p r; simp [fibre])
  simp only [inter_univ,h.wt,sum_const,h.freq] at a
  simp_rw [inter_comm (fibre T r)]
  exact a

theorem row_sq (r : Pos) : 60 ≤ val2 (fibre T) r := by
  let k := fun s => (fibre T r ∩ fibre T s).card
  have l (s : Pos) (_ : s ∈ univ.erase r) : 4*k s ≤ k s*k s+4 := by
    by_cases le : 4 ≤ k s
    · have := Nat.mul_le_mul_right (k s) le
      omega
    have sm : k s = 0 ∨ k s = 1 ∨ k s = 2 ∨ k s = 3 := by omega
    rcases sm with z|z|z|z <;> rw [z]
    all_goals decide
  have diag : k r = 6 := by simp [k,h.freq]
  have b := sum_le_sum l
  have m := sum_erase_add univ k (mem_univ r)
  have n := sum_erase_add univ (fun s => k s * k s) (mem_univ r)
  rw [diag,show ∑ s, k s = 18 from h.row_sum r] at m
  rw [diag] at n
  rw [← mul_sum,sum_add_distrib,sum_const,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin,Nat.nsmul_eq_mul] at b
  change 60 ≤ ∑ s, k s * k s
  omega

theorem est (i j : Ordinary) :
    (T i ∩ T j).card * (T i ∩ T j).card + 3 ≤ 4 * (T i ∩ T j).card := by
  have a := h.meets i j
  have b : (T i ∩ T j).card ≤ 3 := (card_le_card inter_subset_left).trans (h.wt i).le
  have sm : (T i ∩ T j).card = 1 ∨ (T i ∩ T j).card = 2 ∨ (T i ∩ T j).card = 3 := by omega
  rcases sm with z|z|z <;> rw [z]; decide

theorem point_sq (i : Ordinary) : val2 T i ≤ 30 := by
  have x := sum_le_sum (s:=univ) (fun j _ => h.est i j)
  rw [← mul_sum,h.point_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at x
  unfold val2
  omega

theorem exact_sq (i : Ordinary) : val2 T i = 30 := by
  have lo := sum_le_sum (s:=univ) (fun r _ => h.row_sq r)
  have hi : ∀ j ∈ univ, val2 T j ≤ 30 := fun j _ => h.point_sq j
  have eq : ∑ j, val2 T j = ∑ r, val2 (fibre T) r :=
    sq_cross T (fibre T) (by intro a b; simp [fibre])
  apply (sum_eq_sum_iff_of_le hi).mp _ i (mem_univ _)
  apply le_antisymm (sum_le_sum hi)
  rw [eq]
  rw [sum_const,card_univ,Fintype.card_fin] at lo ⊢
  exact lo

theorem meet_cases (i j : Ordinary) : (T i ∩ T j).card = 1 ∨ (T i ∩ T j).card = 3 := by
  have eq := (sum_eq_sum_iff_of_le (s:=univ) (fun k _ => h.est i k)).mp
    (by
      rw [← mul_sum,h.point_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin]
      change val2 T i + 14 • (3:ℕ) = _
      rw [h.exact_sq]; rfl) j (mem_univ _)
  have a := h.meets i j
  have b : (T i ∩ T j).card ≤ 3 := (card_le_card inter_subset_left).trans (h.wt i).le
  have ne : (T i ∩ T j).card ≠ 2 := by intro z; rw [z] at eq; contradiction
  omega

theorem meet_formula (i j : Ordinary) :
    (T i ∩ T j).card = 1 + (if T j = T i then 2 else 0) := by
  by_cases same : T j = T i
  · simp [same,h.wt]
  rw [ite_eq_right same]
  rcases h.meet_cases i j with z|z
  · exact z
  have eq₁ : T i ∩ T j = T i := eq_of_subset_of_card_le inter_subset_left
    ((h.wt i).trans z.symm).le
  have eq₂ : T i ∩ T j = T j := eq_of_subset_of_card_le inter_subset_right
    ((h.wt j).trans z.symm).le
  exact (same (eq₂.symm.trans eq₁)).elim

theorem twice (i : Ordinary) : (univ.filter fun j => T j = T i).card = 2 := by
  have e := h.point_sum i
  simp_rw [h.meet_formula] at e
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at e
  omega

theorem seven : (univ.image T).card = 7 := by
  have m : ∀ t ∈ univ.image T, (univ.filter fun j => T j = t).card = 2 := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact h.twice i
  have all := card_eq_sum_card_fiberwise (s:=univ) (t:=univ.image T) (f:=T)
    (by intro i _; exact mem_image_of_mem T (mem_univ i))
  rw [sum_congr rfl m,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at all
  omega

end Frame
end C1794
