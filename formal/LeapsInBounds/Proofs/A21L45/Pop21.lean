import LeapsInBounds.Proofs.A21L45.Rows21

namespace A21L45.Energy.C21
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

theorem kpop {i : Word} {c : Cells} {G : Finset Word} (h : Group i c G Cell.v 2 16 ⟨0,5,2,3,18⟩)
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
  · have e := h.usage ⟨0,1,0,0,5⟩
    rw [m3] at e
    exact (aux (fun v => v.tail.tail.tail.headD 0)).symm.trans e

theorem aexpand (q : List ℤ) (g : List ℤ → ℤ) (h : q = aQ0 ∨ q = aQ1) :
    g q = occ q aQ0 * g aQ0 + occ q aQ1 * g aQ1 := by
  rcases h with rfl|rfl
  · have hn : aQ0 ≠ aQ1 := by decide +kernel
    simp [occ, *]
  · have hn : aQ1 ≠ aQ0 := by decide +kernel
    simp [occ, *]

theorem apop {i : Word} {c : Cells} {G : Finset Word} (h : Group i c G Cell.a 2 14 ⟨1,2,9,4,24⟩)
    (hm : vs.map (freq c) = ms) :
    0 ≤ pop G (profileOf c vs i) aQ0 ∧
    0 ≤ pop G (profileOf c vs i) aQ1 ∧
    pop G (profileOf c vs i) aQ0 * 1 + pop G (profileOf c vs i) aQ1 * 1 = 2 ∧
    pop G (profileOf c vs i) aQ0 * 0 + pop G (profileOf c vs i) aQ1 * 1 = 1 := by
  have aux (g : List ℤ → ℤ) : (∑ x ∈ G, g (profileOf c vs i x)) =
      pop G (profileOf c vs i) aQ0 * g aQ0 + pop G (profileOf c vs i) aQ1 * g aQ1 := by
    simp only [pop,sum_mul,← sum_add_distrib]
    apply sum_congr rfl; intro x hx
    exact aexpand _ g (arow h hm hx)
  simp only [vs,ms,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hm
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10⟩ := hm
  refine ⟨popNN _ _ _, popNN _ _ _, ?_, ?_⟩
  · have e := aux (fun _ => 1)
    rw [sum_const,nsmul_eq_mul,h.size,mul_one] at e; exact e.symm
  · have e := h.usage ⟨0,0,1,0,6⟩
    rw [m0] at e
    exact (aux (fun v => v.headD 0)).symm.trans e

theorem bexpand (q : List ℤ) (g : List ℤ → ℤ) (h : q = bQ0 ∨ q = bQ1 ∨ q = bQ2 ∨ q = bQ3 ∨ q = bQ4 ∨ q = bQ5 ∨ q = bQ6 ∨ q = bQ7) :
    g q = occ q bQ0 * g bQ0 + occ q bQ1 * g bQ1 + occ q bQ2 * g bQ2 + occ q bQ3 * g bQ3 + occ q bQ4 * g bQ4 + occ q bQ5 * g bQ5 + occ q bQ6 * g bQ6 + occ q bQ7 * g bQ7 := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hn : bQ0 ≠ bQ1 ∧ bQ0 ≠ bQ2 ∧ bQ0 ≠ bQ3 ∧ bQ0 ≠ bQ4 ∧ bQ0 ≠ bQ5 ∧ bQ0 ≠ bQ6 ∧ bQ0 ≠ bQ7 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6⟩ := hn
    simp [occ, *]
  · have hn : bQ1 ≠ bQ0 ∧ bQ1 ≠ bQ2 ∧ bQ1 ≠ bQ3 ∧ bQ1 ≠ bQ4 ∧ bQ1 ≠ bQ5 ∧ bQ1 ≠ bQ6 ∧ bQ1 ≠ bQ7 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6⟩ := hn
    simp [occ, *]
  · have hn : bQ2 ≠ bQ0 ∧ bQ2 ≠ bQ1 ∧ bQ2 ≠ bQ3 ∧ bQ2 ≠ bQ4 ∧ bQ2 ≠ bQ5 ∧ bQ2 ≠ bQ6 ∧ bQ2 ≠ bQ7 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6⟩ := hn
    simp [occ, *]
  · have hn : bQ3 ≠ bQ0 ∧ bQ3 ≠ bQ1 ∧ bQ3 ≠ bQ2 ∧ bQ3 ≠ bQ4 ∧ bQ3 ≠ bQ5 ∧ bQ3 ≠ bQ6 ∧ bQ3 ≠ bQ7 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6⟩ := hn
    simp [occ, *]
  · have hn : bQ4 ≠ bQ0 ∧ bQ4 ≠ bQ1 ∧ bQ4 ≠ bQ2 ∧ bQ4 ≠ bQ3 ∧ bQ4 ≠ bQ5 ∧ bQ4 ≠ bQ6 ∧ bQ4 ≠ bQ7 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6⟩ := hn
    simp [occ, *]
  · have hn : bQ5 ≠ bQ0 ∧ bQ5 ≠ bQ1 ∧ bQ5 ≠ bQ2 ∧ bQ5 ≠ bQ3 ∧ bQ5 ≠ bQ4 ∧ bQ5 ≠ bQ6 ∧ bQ5 ≠ bQ7 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6⟩ := hn
    simp [occ, *]
  · have hn : bQ6 ≠ bQ0 ∧ bQ6 ≠ bQ1 ∧ bQ6 ≠ bQ2 ∧ bQ6 ≠ bQ3 ∧ bQ6 ≠ bQ4 ∧ bQ6 ≠ bQ5 ∧ bQ6 ≠ bQ7 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6⟩ := hn
    simp [occ, *]
  · have hn : bQ7 ≠ bQ0 ∧ bQ7 ≠ bQ1 ∧ bQ7 ≠ bQ2 ∧ bQ7 ≠ bQ3 ∧ bQ7 ≠ bQ4 ∧ bQ7 ≠ bQ5 ∧ bQ7 ≠ bQ6 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6⟩ := hn
    simp [occ, *]

theorem bpop {i : Word} {c : Cells} {G : Finset Word} (h : Group i c G Cell.b 6 10 ⟨1,6,8,6,41⟩)
    (hm : vs.map (freq c) = ms) :
    0 ≤ pop G (profileOf c vs i) bQ0 ∧
    0 ≤ pop G (profileOf c vs i) bQ1 ∧
    0 ≤ pop G (profileOf c vs i) bQ2 ∧
    0 ≤ pop G (profileOf c vs i) bQ3 ∧
    0 ≤ pop G (profileOf c vs i) bQ4 ∧
    0 ≤ pop G (profileOf c vs i) bQ5 ∧
    0 ≤ pop G (profileOf c vs i) bQ6 ∧
    0 ≤ pop G (profileOf c vs i) bQ7 ∧
    pop G (profileOf c vs i) bQ0 * 1 + pop G (profileOf c vs i) bQ1 * 1 + pop G (profileOf c vs i) bQ2 * 1 + pop G (profileOf c vs i) bQ3 * 1 + pop G (profileOf c vs i) bQ4 * 1 + pop G (profileOf c vs i) bQ5 * 1 + pop G (profileOf c vs i) bQ6 * 1 + pop G (profileOf c vs i) bQ7 * 1 = 6 ∧
    pop G (profileOf c vs i) bQ0 * 3 + pop G (profileOf c vs i) bQ1 * 2 + pop G (profileOf c vs i) bQ2 * 2 + pop G (profileOf c vs i) bQ3 * 1 + pop G (profileOf c vs i) bQ4 * 3 + pop G (profileOf c vs i) bQ5 * 3 + pop G (profileOf c vs i) bQ6 * 2 + pop G (profileOf c vs i) bQ7 * 2 = 12 ∧
    pop G (profileOf c vs i) bQ0 * 0 + pop G (profileOf c vs i) bQ1 * 0 + pop G (profileOf c vs i) bQ2 * 1 + pop G (profileOf c vs i) bQ3 * 1 + pop G (profileOf c vs i) bQ4 * 0 + pop G (profileOf c vs i) bQ5 * 1 + pop G (profileOf c vs i) bQ6 * 1 + pop G (profileOf c vs i) bQ7 * 1 = 5 ∧
    pop G (profileOf c vs i) bQ0 * 3 + pop G (profileOf c vs i) bQ1 * 3 + pop G (profileOf c vs i) bQ2 * 3 + pop G (profileOf c vs i) bQ3 * 3 + pop G (profileOf c vs i) bQ4 * 2 + pop G (profileOf c vs i) bQ5 * 2 + pop G (profileOf c vs i) bQ6 * 2 + pop G (profileOf c vs i) bQ7 * 2 = 15 ∧
    pop G (profileOf c vs i) bQ0 * 2 + pop G (profileOf c vs i) bQ1 * 2 + pop G (profileOf c vs i) bQ2 * 1 + pop G (profileOf c vs i) bQ3 * 1 + pop G (profileOf c vs i) bQ4 * 2 + pop G (profileOf c vs i) bQ5 * 2 + pop G (profileOf c vs i) bQ6 * 2 + pop G (profileOf c vs i) bQ7 * 1 = 8 := by
  have aux (g : List ℤ → ℤ) : (∑ x ∈ G, g (profileOf c vs i x)) =
      pop G (profileOf c vs i) bQ0 * g bQ0 + pop G (profileOf c vs i) bQ1 * g bQ1 + pop G (profileOf c vs i) bQ2 * g bQ2 + pop G (profileOf c vs i) bQ3 * g bQ3 + pop G (profileOf c vs i) bQ4 * g bQ4 + pop G (profileOf c vs i) bQ5 * g bQ5 + pop G (profileOf c vs i) bQ6 * g bQ6 + pop G (profileOf c vs i) bQ7 * g bQ7 := by
    simp only [pop,sum_mul,← sum_add_distrib]
    apply sum_congr rfl; intro x hx
    exact bexpand _ g (brow h hm hx)
  simp only [vs,ms,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hm
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10⟩ := hm
  refine ⟨popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · have e := aux (fun _ => 1)
    rw [sum_const,nsmul_eq_mul,h.size,mul_one] at e; exact e.symm
  · have e := h.usage ⟨0,0,1,1,4⟩
    rw [m1] at e
    exact (aux (fun v => v.tail.headD 0)).symm.trans e
  · have e := h.usage ⟨0,1,0,0,5⟩
    rw [m3] at e
    exact (aux (fun v => v.tail.tail.tail.headD 0)).symm.trans e
  · have e := h.usage ⟨0,1,0,1,3⟩
    rw [m4] at e
    exact (aux (fun v => v.tail.tail.tail.tail.headD 0)).symm.trans e
  · have e := h.usage ⟨0,1,1,0,4⟩
    rw [m5] at e
    exact (aux (fun v => v.tail.tail.tail.tail.tail.headD 0)).symm.trans e
end A21L45.Energy.C21
