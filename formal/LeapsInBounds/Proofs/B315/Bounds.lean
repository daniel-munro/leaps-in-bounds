module

public import LeapsInBounds.Proofs.B315.Above
public import LeapsInBounds.Proofs.B315.Below
public import LeapsInBounds.Proofs.B315.Global
public import LeapsInBounds.Proofs.B315.Nine

@[expose] public section

namespace LeapsInBounds.Proofs.B315
open Finset LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 2500000

section
open Sample

variable {A : M} (h : Avoid A)
include h

theorem loose (z : V) : 0 ≤ deg A z ∧ deg A z ≤ 33 := by
  have forbid : z ∉ redNeighbors A z := by simp [h.loopless]
  have room : redNeighbors A z ⊆ univ.erase z := by
    intro w hw
    exact mem_erase.mpr ⟨fun e => by subst w; contradiction,mem_univ _⟩
  have c := card_le_card room
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at c
  have d := card_redNeighbors h z
  exact ⟨deg_nonneg h _,by omega⟩

theorem degrees (z : V) : 9 ≤ deg A z ∧ deg A z ≤ 13 := by
  constructor
  · by_contra! l
    apply Belowabsurd h (S:={z}) _ (singleton_nonempty z)
    refine ⟨loose h,?_⟩
    intro w hw
    have := (loose h z).1
    rw [mem_singleton.mp hw]
    change 0 ≤ deg A z ∧ deg A z ≤ 8
    omega
  by_contra! g
  apply Aboveabsurd h (S:={z}) _ (singleton_nonempty z)
  refine ⟨loose h,?_⟩
  intro w hw
  have := (loose h z).2
  rw [mem_singleton.mp hw]
  change 14 ≤ deg A z ∧ deg A z ≤ 33
  omega

theorem coarse_mass : mass A ≤ 442 := by
  have u := sum_le_sum (s := univ) fun i _ => (degrees h i).2
  simpa [mass] using u
end

/-! Degree and total-degree inequalities used in the structural argument. -/
section
open Sample

variable {A : M} (h : Avoid A)
include h

theorem mass_high : mass A ≤ 414 := by
  have pair : ∃ z, mass A = 2*z := even_double_sum A h.symm h.loopless
  obtain ⟨k,hk⟩ := pair
  by_contra! fail
  apply Globalabsurd h _ (by omega) univ_nonempty
  exact ⟨loose h,fun i _ => loose h i⟩

theorem has_nine (v : V) (hv : deg A v = 9) : mass A ≤ 408 := by
  have pair : ∃ z, mass A = 2*z := even_double_sum A h.symm h.loopless
  obtain ⟨k,hk⟩ := pair
  by_contra! fail
  apply Nineabsurd h (S:={v}) _ (by omega) (singleton_nonempty v)
  refine ⟨degrees h,?_⟩
  intro i hi
  rw [mem_singleton.mp hi,hv]
  decide

theorem ranges : Range A :=
  ⟨fun v => (degrees h v).1,fun v => (degrees h v).2,mass_high h,has_nine h⟩

end

end LeapsInBounds.Proofs.B315
