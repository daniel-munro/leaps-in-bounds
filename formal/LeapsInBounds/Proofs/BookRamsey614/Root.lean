module

public import LeapsInBounds.Proofs.BookRamsey614.Dense

@[expose] public section

/-!
# Choosing a root with few unused pages
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Graph} {o : V}

structure Root (A : Graph) (o : V) : Prop extends Frame A where
  ho : loss A o = 0
  choice : (load A o ≤ 4 ∧ (∀ i, loss A i = 0 → load A o ≤ load A i) ∧ bill A o ≤ 2) ∨
    ((∑ j ∈ N A o, excess A j) ≤ 1 ∧ bill A o = 0)

variable (h : Frame A)
include h

theorem Frame.lowBill (ho : loss A o = 0) (minim : ∀ i, loss A i = 0 → load A o ≤ load A i)
    (pos : 0 < total A) : bill A o ≤ 2 := by
  have v := h.high ho
  have t := h.even_bill o
  have u := h.toll o
  by_contra! e
  have l : total A ≤ 2 * load A o := by omega
  have w (i : V) : total A - 2 * loss A i ≤ 2 * load A i := by
    have m := h.small i
    by_cases b : loss A i = 0
    · specialize minim _ b; omega
    have x := h.lowLoad i (by omega)
    omega
  have q := sum_le_sum (s:=univ) (fun i _ => w i)
  simp only [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    show (∑ i, loss A i) = total A from rfl] at q
  have := h.limits
  have := h.mass_le
  omega

theorem Frame.regular_root (zero : total A = 0) : ∃ o, Root A o := by
  have all (i : V) : loss A i = 0 ∧ load A i = 0 := by
    have u := h.small i
    have v := h.rooms i
    omega
  by_contra! e
  have t (i : V) : BookRamseyRow4.triAt A i = 86 := by
    have b : 2 < bill A i := by
      by_contra! p
      exact e i ⟨h,(all i).1,Or.inl ⟨by rw [(all i).2];decide,
        fun x _ => (all i).2.trans_le (h.rooms x).1,p⟩⟩
    have u := h.toll i
    have q := h.high (all i).1
    have r := h.even_bill i
    have a := all i
    have y : bill A i = 4 := by omega
    have f := h.triangles i
    have m := a.1
    unfold loss at m
    omega
  have dv := BookRamseyRow4.six_dvd_tri h.ok
  simp only [t,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at dv
  norm_num at dv

theorem Frame.choose : ∃ o, Root A o := by
  by_cases b : total A = 0
  · exact h.regular_root b
  by_cases d : ∀ i, loss A i = 0 → 5 ≤ load A i
  · obtain ⟨i,e,t⟩ := h.light d
    exact ⟨i,h,e,Or.inr ⟨t,(h.high e).2.2 (d i e)⟩⟩
  push Not at d
  obtain ⟨i,hi,x⟩ := d
  let H := univ.filter fun i => loss A i = 0
  have j : i ∈ H := mem_filter.mpr ⟨mem_univ _,hi⟩
  obtain ⟨o,ho,m⟩ := exists_min_image H (load A) ⟨i,j⟩
  have e := (mem_filter.mp ho).2
  have v (p) (w : loss A p = 0) := m p (mem_filter.mpr ⟨mem_univ _,w⟩)
  have t := m i j
  exact ⟨o,h,e,Or.inl ⟨by omega,v,h.lowBill e v (by have := h.limits; omega)⟩⟩
end LeapsInBounds.Proofs.BookRamsey614
