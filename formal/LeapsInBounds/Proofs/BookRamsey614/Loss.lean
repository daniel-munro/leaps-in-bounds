module

public import LeapsInBounds.Proofs.BookRamsey614.Reduction

@[expose] public section

/-!
# Degree losses and unused pages at maximum degree eighteen
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

abbrev V := Fin 41
abbrev Graph := V → V → ℤ
abbrev N (A : Graph) := redNeighbors A
abbrev D (A : Graph) := deficit 5 13 A
abbrev delta (A : Graph) := rowDeficit 5 13 A

def loss (A : Graph) (i : V) := 18 - deg A i
def total (A : Graph) := ∑ i, loss A i
def load (A : Graph) (i : V) := ∑ j ∈ N A i, loss A j
def bill (A : Graph) (i : V) := ∑ j ∈ N A i, D A i j
def share (A : Graph) (i j : V) := ∑ u ∈ N A i, D A j u
def excess (A : Graph) (i : V) := max 0 (loss A i - 1)
def extra (A : Graph) := ∑ i, excess A i

structure Frame (A : Graph) : Prop where
  ok : Avoiding 5 13 A
  small : ∀ i, 0 ≤ loss A i
  full : ∃ i, loss A i = 0

variable {A : Graph} {i j : V}

@[simp] theorem mem_N : j ∈ N A i ↔ A i j = 1 := by simp [N, redNeighbors]

theorem base_frame (h : Avoiding 5 13 A) : Frame A := by
  obtain ⟨o,_,top⟩ := exists_max_image (univ : Finset V) (deg A) univ_nonempty
  have m (x) := top x (mem_univ x)
  have e := exact_max h o m
  exact ⟨h,fun x => sub_nonneg.mpr (by rw [← e]; exact m x),o,sub_eq_zero.mpr e.symm⟩

theorem row (A : Graph) (i : V) : (∑ x, A i x) = deg A i := rfl

variable (h : Frame A)
include h

theorem Frame.flip (e : j ∈ N A i) : i ∈ N A j := mem_N.mpr ((h.ok.symm j i).trans (mem_N.mp e))

theorem Frame.no_loop (i : V) : i ∉ N A i := by simp [h.ok.loopless]

theorem Frame.size (i : V) : ((N A i).card : ℤ) = 18 - loss A i := by
  rw [card_redNeighbors h.ok,loss]; ring

theorem Frame.weights (i : V) (f : V → ℤ) :
    ∑ x ∈ N A i, f x = ∑ x, A i x * f x := by
  rw [N,redNeighbors,sum_filter]
  apply sum_congr rfl
  intro x _
  rcases h.ok.binary i x with e|e <;> simp [e]

theorem Frame.charge (i : V) :
    delta A i = 4 + loss A i - loss A i ^ 2 - total A + 2 * load A i := by
  rw [delta,deficit_row_sum,load,h.weights,total]
  unfold loss
  simp only [sum_sub_distrib,mul_sub,← sum_mul,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,row]
  norm_num
  ring

theorem Frame.mass : (∑ i, load A i) = 18 * total A - ∑ i, loss A i ^ 2 := by
  simp only [load,h.weights]
  rw [sum_comm,total,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul,sum_congr rfl (fun j _ => h.ok.symm j i),row]
  unfold loss; ring

theorem Frame.toll (i : V) : 0 ≤ bill A i ∧ bill A i ≤ delta A i := by
  exact ⟨sum_nonneg (fun j _ => deficit_nonnegative h.ok i j),
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => deficit_nonnegative h.ok i j)⟩

theorem Frame.rowShare (i j : V) : 0 ≤ share A i j ∧ share A i j ≤ delta A j :=
  ⟨sum_nonneg (fun u _ => deficit_nonnegative h.ok j u),
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ => deficit_nonnegative h.ok j u)⟩

theorem Frame.rooms (i : V) : 0 ≤ load A i ∧ load A i + loss A i ≤ total A := by
  refine ⟨sum_nonneg (fun j _ => h.small j),?_⟩
  have sub := sum_le_sum_of_subset_of_nonneg (subset_univ (insert i (N A i)))
    (fun j _ _ => h.small j)
  rw [sum_insert (h.no_loop _)] at sub
  exact (add_comm _ _).trans_le sub

theorem Frame.triangles (i : V) : bill A i = 5 * deg A i - BookRamseyRow4.triAt A i := by
    rw [bill,h.weights,deg,mul_sum,BookRamseyRow4.triAt,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    have e : (∑ u, A i j * A i u * A j u) = A i j * common A i j := by
      rw [common,mul_sum]
      exact sum_congr rfl fun u _ => by rw [h.ok.symm u j]; ring
    rw [e]
    rcases h.ok.binary i j with a|a
    · rw [a];ring
    rw [red_common h.ok i j a,a,D];ring

theorem Frame.even_bill (i : V) : bill A i % 2 = loss A i % 2 := by
  have t := h.triangles i
  obtain ⟨k,hk⟩ := BookRamseyRow4.triAt_even h.ok i
  unfold loss
  omega

theorem Frame.even_total : total A % 2 = 0 := by
  let p (i j : V) := if i < j then A i j else 0
  have e : ∀ i j, A i j = p i j + p j i := by
    intro i j
    rcases lt_trichotomy i j with l|l|l
    · simp [p,l,not_lt.mpr l.le]
    · subst j; simp [p,h.ok.loopless]
    simp [p,l,not_lt.mpr l.le,h.ok.symm i j]
  have m : (∑ i, deg A i) = 2 * ∑ i, ∑ j, p i j := by
    have t : (∑ i, ∑ j, p j i) = ∑ i, ∑ j, p i j := sum_comm
    unfold deg
    simp only [e, sum_add_distrib,t,two_mul]
  rw [total]
  unfold loss
  rw [sum_sub_distrib,m,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  omega

theorem Frame.mass_le : (∑ i, load A i) ≤ 17 * total A - 2 * extra A := by
  have t : total A + 2 * extra A ≤ ∑ i, loss A i ^ 2 := by
    rw [total,extra,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have u := h.small i
    by_cases z : loss A i = 0
    · simp [excess,z]
    rw [excess,max_eq_right (by omega)]
    nlinarith [BookRamseyRow4.quad_ge (loss A i) 1]
  linarith [h.mass]
end LeapsInBounds.Proofs.BookRamsey614
