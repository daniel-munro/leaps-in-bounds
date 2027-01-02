import LeapsInBounds.Proofs.ZSq40

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Forty
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000

abbrev I := Fin 40
abbrev Full (M : Board 40) := Dense 265 M

variable {M : Board 40} {i j k p a b c : I} {S T : Finset I}

def high (M : Board 40) := univ.filter fun i => deg M i = 7
def low (M : Board 40) := univ.filter fun i => deg M i = 6

@[simp] theorem high_deg : i ∈ high M ↔ deg M i = 7 := by simp [high]
@[simp] theorem low_deg : i ∈ low M ↔ deg M i = 6 := by simp [low]

def fee := table [0,0,0,0,0,0,0,1,3,5,7,9,11,13,15]

theorem budget (h : Full M) :
    (∑ i, (fee (deg M i):ℤ)) ≤ (25:ℤ) := Square40.rule29 h

theorem regular (h : Full M) (i : I) : i ∈ low M ∨ i ∈ high M := by
  have q (j : I) : (deg M j:ℤ) ≤ 6 + (fee (deg M j):ℤ) := by
    have g := small_degrees (b:=14) h (by decide) j
    generalize deg M j = u at *
    interval_cases u <;> decide
  rw [low_deg,high_deg]
  by_contra! e
  have k : (deg M i:ℤ) < 6 + (fee (deg M i):ℤ) := by
    have g := small_degrees (b:=14) h (by decide) i
    generalize deg M i = u at *
    interval_cases u <;> first | decide | omega
  have a := sum_lt_sum (s:=(univ:Finset I)) (fun j _ => q j) ⟨i,mem_univ i,k⟩
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,degrees] at a
  have v := budget h
  have t := lt_of_lt_of_le a (add_le_add (le_refl _) v)
  have := h.large
  omega

theorem low_iff (h : Full M) : i ∈ low M ↔ i ∉ high M := by
  have := regular h i
  simp only [low_deg,high_deg] at *
  omega

def bit (M : Board 40) (i : I) : ℤ := if i ∈ high M then 1 else 0

theorem bit_nonneg (M : Board 40) (i : I) : 0 ≤ bit M i := by unfold bit;split <;> decide

theorem bit_deg (h : Full M) (i : I) : (deg M i:ℤ) = 6 + bit M i := by
  unfold bit
  by_cases t : i ∈ high M
  · rw [ite_eq_left t,high_deg.mp t]
    rfl
  · rw [ite_eq_right t,low_deg.mp ((low_iff h).mpr t)]
    rfl

theorem bit_sum (h : Full M) : ∑ i, bit M i = 25 := by
  have z (i : I) : bit M i = (fee (deg M i):ℤ) := by
    unfold bit
    rcases regular h i with x|x
    · rw [ite_eq_right ((low_iff h).mp x),low_deg.mp x]
      decide
    · rw [ite_eq_left x,high_deg.mp x]
      decide
  have r : (ones M:ℤ) = 40*6 + ∑ i, bit M i := by
    rw [←degrees]
    simp only [bit_deg h,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    rfl
  have k := budget h
  simp only [←z] at k
  apply le_antisymm
  · exact k
  · have := h.large
    rw [r] at this
    exact le_of_add_le_add_left (show 40*6 + (25:ℤ) ≤ 40*6 + ∑ i, bit M i from this)

theorem high_count (h : Full M) : (high M).card = 25 := by
  have t := bit_sum h
  unfold bit at t
  rw [sum_boole] at t
  have eq : univ.filter (fun i => i ∈ high M) = high M := by ext; simp
  rw [eq] at t
  omega

theorem low_count (h : Full M) : (low M).card = 15 := by
  have z : low M = univ \ high M := by ext; simp [low_iff h]
  rw [z,card_sdiff_of_subset (subset_univ _),high_count h]
  decide

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Forty
