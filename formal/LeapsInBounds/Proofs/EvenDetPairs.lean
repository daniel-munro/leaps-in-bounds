module
public import LeapsInBounds.Proofs.HadamardGapEnergy

/-!
# Two equal parity classes in order 2 modulo 4

Work with R = M Mᵀ - (n-2) I. Its minimum squared norm in this case is
2 n². Away from that minimum there is a discrete jump.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.EvenDet
open LeapsInBounds.HadamardMaxdet LeapsInBounds.Proofs.HadamardGap Matrix Finset
set_option maxHeartbeats 900000

variable {n : ℕ}
def R (M : Mat n) (i j : Fin n) := corr M i j - (if i = j then (n:ℤ)-2 else 0)
def second (M : Mat n) := ∑ i, ∑ j, R M i j ^ 2
def third (M : Mat n) := ∑ i, ∑ j, ∑ k, R M i j * R M j k * R M k i
def club (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then s else sᶜ
def ideal (s : Finset (Fin n)) (i j : Fin n) : ℤ := if j ∈ club s i then 4 else 0

structure Split (M : Mat n) (s : Finset (Fin n)) : Prop where
  sign : IsSignMatrix M
  half : 2*s.card = n
  residue : ∀ i j, R M i j % 4 = if j ∈ club s i then 2 else 0

def Flat (M : Mat n) (s : Finset (Fin n)) := ∀ i j, R M i j ^ 2 = ideal s i j

variable {M : Mat n} {s : Finset (Fin n)}
theorem flip (M : Mat n) (i j : Fin n) : R M i j = R M j i := by
  simp only [R,corr_comm M i j,eq_comm (a:=i) (b:=j)]

theorem Split.dual (h : Split M s) : Split M sᶜ := by
  refine ⟨h.sign,?_,?_⟩
  · have := h.half
    rw [Finset.card_compl,Fintype.card_fin]
    omega
  · intro i j
    rw [h.residue]
    have e : club sᶜ i = club s i := by by_cases b : i ∈ s <;> simp [club,b]
    simp only [e]

theorem Flat.dual (h : Flat M s) : Flat M sᶜ := by
  intro i j
  rw [h]
  have e : club sᶜ i = club s i := by by_cases b : i ∈ s <;> simp [club,b]
  simp only [ideal,e]

theorem Split.room (h : Split M s) (i : Fin n) : 2*(club s i).card = n := by
  unfold club
  split
  · exact h.half
  · exact h.dual.half

theorem Split.baseline (h : Split M s) (i : Fin n) :
    ∑ j, ideal s i j = 2*(n:ℤ) := by
  simp only [ideal,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  have t : (2:ℤ)*(club s i).card = n := by exact_mod_cast h.room i
  linarith

theorem Split.minimal (h : Split M s) (i j : Fin n) :
    R M i j ^ 2 = ideal s i j ∨ ideal s i j + 16 ≤ R M i j ^ 2 := by
  have f := h.residue i j
  unfold ideal
  split_ifs at f ⊢
  · by_cases a : R M i j = 2 ∨ R M i j = -2
    · rcases a with a|a <;> left <;> rw [a] <;> decide
    · right
      have : R M i j ≤ -6 ∨ 6 ≤ R M i j := by omega
      rcases this with e|e <;> nlinarith
  · by_cases a : R M i j = 0
    · left; rw [a]; decide
    · right
      have : R M i j ≤ -4 ∨ 4 ≤ R M i j := by omega
      rcases this with e|e <;> nlinarith

theorem Split.bound (h : Split M s) (i j : Fin n) : ideal s i j ≤ R M i j ^ 2 := by
  have := h.minimal i j
  omega

theorem Split.dichotomy (h : Split M s) :
    (Flat M s ∧ second M = 2*(n:ℤ)^2) ∨ 2*(n:ℤ)^2+16 ≤ second M := by
  have base : ∑ i, ∑ j, ideal s i j = 2*(n:ℤ)^2 := by
    simp_rw [h.baseline]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  by_cases flat : Flat M s
  · left
    refine ⟨flat,?_⟩
    unfold second
    unfold Flat at flat
    simp_rw [flat]
    exact base
  · right
    unfold Flat at flat
    push Not at flat
    obtain ⟨i,j,hij⟩ := flat
    have a := (h.minimal i j).resolve_left hij
    have t : 16 ≤ ∑ u, ∑ v, (R M u v ^ 2 - ideal s u v) := by
      apply le_trans (show 16 ≤ R M i j ^ 2 - ideal s i j by omega)
      apply le_trans (single_le_sum (s:=univ) (f:=fun v => R M i v ^ 2 - ideal s i v)
        (fun v _ => sub_nonneg.mpr (h.bound i v)) (mem_univ j))
      exact single_le_sum (f:=fun u => ∑ v, (R M u v ^ 2 - ideal s u v))
        (fun u _ => sum_nonneg fun v _ => sub_nonneg.mpr (h.bound u v)) (mem_univ i)
    simp only [sum_sub_distrib,base] at t
    unfold second
    omega

theorem norm_row (h : IsSignMatrix M) (i : Fin n) :
    ∑ j, corr M i j ^ 2 = (n:ℤ)^2-4 + ∑ j, R M i j ^ 2 := by
  have e (j : Fin n) : corr M i j ^ 2 =
      (if i = j then (n:ℤ)^2-4 else 0) + R M i j ^ 2 := by
    by_cases a : i=j
    · subst j
      simp only [R,diagonal h,ite_true]
      ring
    · simp [R,a]
  simp_rw [e]
  simp [sum_add_distrib]

theorem moment_swap (h : IsSignMatrix M) : second Mᵀ = second M := by
  have t := trace_exchange M
  simp only [norm_row h,norm_row (transSign h),sum_add_distrib] at t
  exact (add_left_cancel t).symm

end LeapsInBounds.Proofs.EvenDet
