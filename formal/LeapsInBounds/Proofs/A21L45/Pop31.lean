import LeapsInBounds.Proofs.A21L45.Rows31

namespace A21L45.Energy.C31
open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 6500000

theorem kexpand (q : List ℤ) (g : List ℤ → ℤ) (h : q = kQ0 ∨ q = kQ1) :
    g q = occ q kQ0 * g kQ0 + occ q kQ1 * g kQ1 := by
  rcases h with rfl|rfl
  · have hn : kQ0 ≠ kQ1 := by decide +kernel
    simp [occ, *]
  · have hn : kQ1 ≠ kQ0 := by decide +kernel
    simp [occ, *]

theorem kpop {i : Word} {c : Cells} {G : Finset Word} (h : Group i c G Cell.v 2 16 ⟨0,5,3,3,15⟩)
    (hm : vs.map (freq c) = ms) :
    0 ≤ pop G (profileOf c vs i) kQ0 ∧
    0 ≤ pop G (profileOf c vs i) kQ1 ∧
    pop G (profileOf c vs i) kQ0 * 1 + pop G (profileOf c vs i) kQ1 * 1 = 2 ∧
    pop G (profileOf c vs i) kQ0 * 0 + pop G (profileOf c vs i) kQ1 * 1 = 1 := by
  have aux (g : List ℤ → ℤ) : (∑ x ∈ G, g (profileOf c vs i x)) =
      pop G (profileOf c vs i) kQ0 * g kQ0 + pop G (profileOf c vs i) kQ1 * g kQ1 := by
    simp only [pop,sum_mul,← sum_add_distrib]
    apply sum_congr rfl; intro x hx
    exact kexpand _ g (krow h hm hx)
  simp only [vs,ms,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hm
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10⟩ := hm
  refine ⟨popNN _ _ _, popNN _ _ _, ?_, ?_⟩
  · have e := aux (fun _ => 1)
    rw [sum_const,nsmul_eq_mul,h.size,mul_one] at e; exact e.symm
  · have e := h.usage ⟨0,1,1,0,3⟩
    rw [m3] at e
    exact (aux (fun v => v.tail.tail.tail.headD 0)).symm.trans e

theorem aexpand (q : List ℤ) (g : List ℤ → ℤ) (h : q = aQ0 ∨ q = aQ1 ∨ q = aQ2 ∨ q = aQ3 ∨ q = aQ4) :
    g q = occ q aQ0 * g aQ0 + occ q aQ1 * g aQ1 + occ q aQ2 * g aQ2 + occ q aQ3 * g aQ3 + occ q aQ4 * g aQ4 := by
  rcases h with rfl|rfl|rfl|rfl|rfl
  · have hn : aQ0 ≠ aQ1 ∧ aQ0 ≠ aQ2 ∧ aQ0 ≠ aQ3 ∧ aQ0 ≠ aQ4 := by decide +kernel
    obtain ⟨n0,n1,n2,n3⟩ := hn
    simp [occ, *]
  · have hn : aQ1 ≠ aQ0 ∧ aQ1 ≠ aQ2 ∧ aQ1 ≠ aQ3 ∧ aQ1 ≠ aQ4 := by decide +kernel
    obtain ⟨n0,n1,n2,n3⟩ := hn
    simp [occ, *]
  · have hn : aQ2 ≠ aQ0 ∧ aQ2 ≠ aQ1 ∧ aQ2 ≠ aQ3 ∧ aQ2 ≠ aQ4 := by decide +kernel
    obtain ⟨n0,n1,n2,n3⟩ := hn
    simp [occ, *]
  · have hn : aQ3 ≠ aQ0 ∧ aQ3 ≠ aQ1 ∧ aQ3 ≠ aQ2 ∧ aQ3 ≠ aQ4 := by decide +kernel
    obtain ⟨n0,n1,n2,n3⟩ := hn
    simp [occ, *]
  · have hn : aQ4 ≠ aQ0 ∧ aQ4 ≠ aQ1 ∧ aQ4 ≠ aQ2 ∧ aQ4 ≠ aQ3 := by decide +kernel
    obtain ⟨n0,n1,n2,n3⟩ := hn
    simp [occ, *]

theorem apop {i : Word} {c : Cells} {G : Finset Word} (h : Group i c G Cell.a 3 14 ⟨1,2,11,4,20⟩)
    (hm : vs.map (freq c) = ms) :
    0 ≤ pop G (profileOf c vs i) aQ0 ∧
    0 ≤ pop G (profileOf c vs i) aQ1 ∧
    0 ≤ pop G (profileOf c vs i) aQ2 ∧
    0 ≤ pop G (profileOf c vs i) aQ3 ∧
    0 ≤ pop G (profileOf c vs i) aQ4 ∧
    pop G (profileOf c vs i) aQ0 * 1 + pop G (profileOf c vs i) aQ1 * 1 + pop G (profileOf c vs i) aQ2 * 1 + pop G (profileOf c vs i) aQ3 * 1 + pop G (profileOf c vs i) aQ4 * 1 = 3 ∧
    pop G (profileOf c vs i) aQ0 * 1 + pop G (profileOf c vs i) aQ1 * 0 + pop G (profileOf c vs i) aQ2 * 1 + pop G (profileOf c vs i) aQ3 * 1 + pop G (profileOf c vs i) aQ4 * 0 = 2 ∧
    pop G (profileOf c vs i) aQ0 * 1 + pop G (profileOf c vs i) aQ1 * 1 + pop G (profileOf c vs i) aQ2 * 0 + pop G (profileOf c vs i) aQ3 * 0 + pop G (profileOf c vs i) aQ4 * 0 = 1 ∧
    pop G (profileOf c vs i) aQ0 * 0 + pop G (profileOf c vs i) aQ1 * 0 + pop G (profileOf c vs i) aQ2 * 1 + pop G (profileOf c vs i) aQ3 * 0 + pop G (profileOf c vs i) aQ4 * 0 = 1 := by
  have aux (g : List ℤ → ℤ) : (∑ x ∈ G, g (profileOf c vs i x)) =
      pop G (profileOf c vs i) aQ0 * g aQ0 + pop G (profileOf c vs i) aQ1 * g aQ1 + pop G (profileOf c vs i) aQ2 * g aQ2 + pop G (profileOf c vs i) aQ3 * g aQ3 + pop G (profileOf c vs i) aQ4 * g aQ4 := by
    simp only [pop,sum_mul,← sum_add_distrib]
    apply sum_congr rfl; intro x hx
    exact aexpand _ g (arow h hm hx)
  simp only [vs,ms,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hm
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10⟩ := hm
  refine ⟨popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, ?_, ?_, ?_, ?_⟩
  · have e := aux (fun _ => 1)
    rw [sum_const,nsmul_eq_mul,h.size,mul_one] at e; exact e.symm
  · have e := h.usage ⟨0,0,2,0,5⟩
    rw [m0] at e
    exact (aux (fun v => v.headD 0)).symm.trans e
  · have e := h.usage ⟨0,1,1,0,3⟩
    rw [m3] at e
    exact (aux (fun v => v.tail.tail.tail.headD 0)).symm.trans e
  · have e := h.usage ⟨0,1,1,1,1⟩
    rw [m5] at e
    exact (aux (fun v => v.tail.tail.tail.tail.tail.headD 0)).symm.trans e

theorem bexpand (q : List ℤ) (g : List ℤ → ℤ) (h : q = bQ0 ∨ q = bQ1 ∨ q = bQ2 ∨ q = bQ3) :
    g q = occ q bQ0 * g bQ0 + occ q bQ1 * g bQ1 + occ q bQ2 * g bQ2 + occ q bQ3 * g bQ3 := by
  rcases h with rfl|rfl|rfl|rfl
  · have hn : bQ0 ≠ bQ1 ∧ bQ0 ≠ bQ2 ∧ bQ0 ≠ bQ3 := by decide +kernel
    obtain ⟨n0,n1,n2⟩ := hn
    simp [occ, *]
  · have hn : bQ1 ≠ bQ0 ∧ bQ1 ≠ bQ2 ∧ bQ1 ≠ bQ3 := by decide +kernel
    obtain ⟨n0,n1,n2⟩ := hn
    simp [occ, *]
  · have hn : bQ2 ≠ bQ0 ∧ bQ2 ≠ bQ1 ∧ bQ2 ≠ bQ3 := by decide +kernel
    obtain ⟨n0,n1,n2⟩ := hn
    simp [occ, *]
  · have hn : bQ3 ≠ bQ0 ∧ bQ3 ≠ bQ1 ∧ bQ3 ≠ bQ2 := by decide +kernel
    obtain ⟨n0,n1,n2⟩ := hn
    simp [occ, *]

theorem bpop {i : Word} {c : Cells} {G : Finset Word} (h : Group i c G Cell.b 5 10 ⟨1,6,12,6,35⟩)
    (hm : vs.map (freq c) = ms) :
    0 ≤ pop G (profileOf c vs i) bQ0 ∧
    0 ≤ pop G (profileOf c vs i) bQ1 ∧
    0 ≤ pop G (profileOf c vs i) bQ2 ∧
    0 ≤ pop G (profileOf c vs i) bQ3 ∧
    pop G (profileOf c vs i) bQ0 * 1 + pop G (profileOf c vs i) bQ1 * 1 + pop G (profileOf c vs i) bQ2 * 1 + pop G (profileOf c vs i) bQ3 * 1 = 5 ∧
    pop G (profileOf c vs i) bQ0 * 2 + pop G (profileOf c vs i) bQ1 * 3 + pop G (profileOf c vs i) bQ2 * 2 + pop G (profileOf c vs i) bQ3 * 2 = 12 ∧
    pop G (profileOf c vs i) bQ0 * 1 + pop G (profileOf c vs i) bQ1 * 1 + pop G (profileOf c vs i) bQ2 * 0 + pop G (profileOf c vs i) bQ3 * 0 = 3 ∧
    pop G (profileOf c vs i) bQ0 * 0 + pop G (profileOf c vs i) bQ1 * 0 + pop G (profileOf c vs i) bQ2 * 1 + pop G (profileOf c vs i) bQ3 * 0 = 1 := by
  have aux (g : List ℤ → ℤ) : (∑ x ∈ G, g (profileOf c vs i x)) =
      pop G (profileOf c vs i) bQ0 * g bQ0 + pop G (profileOf c vs i) bQ1 * g bQ1 + pop G (profileOf c vs i) bQ2 * g bQ2 + pop G (profileOf c vs i) bQ3 * g bQ3 := by
    simp only [pop,sum_mul,← sum_add_distrib]
    apply sum_congr rfl; intro x hx
    exact bexpand _ g (brow h hm hx)
  simp only [vs,ms,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hm
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10⟩ := hm
  refine ⟨popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, ?_, ?_, ?_, ?_⟩
  · have e := aux (fun _ => 1)
    rw [sum_const,nsmul_eq_mul,h.size,mul_one] at e; exact e.symm
  · have e := h.usage ⟨0,1,0,1,3⟩
    rw [m2] at e
    exact (aux (fun v => v.tail.tail.headD 0)).symm.trans e
  · have e := h.usage ⟨0,1,1,0,3⟩
    rw [m3] at e
    exact (aux (fun v => v.tail.tail.tail.headD 0)).symm.trans e
  · have e := h.usage ⟨0,1,1,1,1⟩
    rw [m5] at e
    exact (aux (fun v => v.tail.tail.tail.tail.tail.headD 0)).symm.trans e
end A21L45.Energy.C31
