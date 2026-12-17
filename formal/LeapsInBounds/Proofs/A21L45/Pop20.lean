import LeapsInBounds.Proofs.A21L45.Rows20

namespace A21L45.Energy.C20
open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 6500000

theorem kexpand (q : List ℤ) (g : List ℤ → ℤ) (h : q = kQ0 ∨ q = kQ1 ∨ q = kQ2 ∨ q = kQ3) :
    g q = occ q kQ0 * g kQ0 + occ q kQ1 * g kQ1 + occ q kQ2 * g kQ2 + occ q kQ3 * g kQ3 := by
  rcases h with rfl|rfl|rfl|rfl
  · have hn : kQ0 ≠ kQ1 ∧ kQ0 ≠ kQ2 ∧ kQ0 ≠ kQ3 := by decide +kernel
    obtain ⟨n0,n1,n2⟩ := hn
    simp [occ, *]
  · have hn : kQ1 ≠ kQ0 ∧ kQ1 ≠ kQ2 ∧ kQ1 ≠ kQ3 := by decide +kernel
    obtain ⟨n0,n1,n2⟩ := hn
    simp [occ, *]
  · have hn : kQ2 ≠ kQ0 ∧ kQ2 ≠ kQ1 ∧ kQ2 ≠ kQ3 := by decide +kernel
    obtain ⟨n0,n1,n2⟩ := hn
    simp [occ, *]
  · have hn : kQ3 ≠ kQ0 ∧ kQ3 ≠ kQ1 ∧ kQ3 ≠ kQ2 := by decide +kernel
    obtain ⟨n0,n1,n2⟩ := hn
    simp [occ, *]

theorem kpop {i : Word} {c : Cells} {G : Finset Word} (h : Group i c G Cell.v 2 16 ⟨0,5,2,3,18⟩)
    (hm : vs.map (freq c) = ms) :
    0 ≤ pop G (profileOf c vs i) kQ0 ∧
    0 ≤ pop G (profileOf c vs i) kQ1 ∧
    0 ≤ pop G (profileOf c vs i) kQ2 ∧
    0 ≤ pop G (profileOf c vs i) kQ3 ∧
    pop G (profileOf c vs i) kQ0 * 1 + pop G (profileOf c vs i) kQ1 * 1 + pop G (profileOf c vs i) kQ2 * 1 + pop G (profileOf c vs i) kQ3 * 1 = 2 ∧
    pop G (profileOf c vs i) kQ0 * 0 + pop G (profileOf c vs i) kQ1 * 1 + pop G (profileOf c vs i) kQ2 * 1 + pop G (profileOf c vs i) kQ3 * 2 = 2 ∧
    pop G (profileOf c vs i) kQ0 * 1 + pop G (profileOf c vs i) kQ1 * 1 + pop G (profileOf c vs i) kQ2 * 0 + pop G (profileOf c vs i) kQ3 * 0 = 1 := by
  have aux (g : List ℤ → ℤ) : (∑ x ∈ G, g (profileOf c vs i x)) =
      pop G (profileOf c vs i) kQ0 * g kQ0 + pop G (profileOf c vs i) kQ1 * g kQ1 + pop G (profileOf c vs i) kQ2 * g kQ2 + pop G (profileOf c vs i) kQ3 * g kQ3 := by
    simp only [pop,sum_mul,← sum_add_distrib]
    apply sum_congr rfl; intro x hx
    exact kexpand _ g (krow h hm hx)
  simp only [vs,ms,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hm
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11⟩ := hm
  refine ⟨popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, ?_, ?_, ?_⟩
  · have e := aux (fun _ => 1)
    rw [sum_const,nsmul_eq_mul,h.size,mul_one] at e; exact e.symm
  · have e := h.usage ⟨0,1,0,0,5⟩
    rw [m3] at e
    exact (aux (fun v => v.tail.tail.tail.headD 0)).symm.trans e
  · have e := h.usage ⟨0,1,1,0,4⟩
    rw [m5] at e
    exact (aux (fun v => v.tail.tail.tail.tail.tail.headD 0)).symm.trans e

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
    pop G (profileOf c vs i) aQ0 * 1 + pop G (profileOf c vs i) aQ1 * 0 = 1 := by
  have aux (g : List ℤ → ℤ) : (∑ x ∈ G, g (profileOf c vs i x)) =
      pop G (profileOf c vs i) aQ0 * g aQ0 + pop G (profileOf c vs i) aQ1 * g aQ1 := by
    simp only [pop,sum_mul,← sum_add_distrib]
    apply sum_congr rfl; intro x hx
    exact aexpand _ g (arow h hm hx)
  simp only [vs,ms,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hm
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11⟩ := hm
  refine ⟨popNN _ _ _, popNN _ _ _, ?_, ?_⟩
  · have e := aux (fun _ => 1)
    rw [sum_const,nsmul_eq_mul,h.size,mul_one] at e; exact e.symm
  · have e := h.usage ⟨0,1,1,0,4⟩
    rw [m5] at e
    exact (aux (fun v => v.tail.tail.tail.tail.tail.headD 0)).symm.trans e

theorem bexpand (q : List ℤ) (g : List ℤ → ℤ) (h : q = bQ0 ∨ q = bQ1 ∨ q = bQ2 ∨ q = bQ3 ∨ q = bQ4 ∨ q = bQ5 ∨ q = bQ6 ∨ q = bQ7 ∨ q = bQ8 ∨ q = bQ9 ∨ q = bQ10 ∨ q = bQ11 ∨ q = bQ12 ∨ q = bQ13 ∨ q = bQ14 ∨ q = bQ15 ∨ q = bQ16) :
    g q = occ q bQ0 * g bQ0 + occ q bQ1 * g bQ1 + occ q bQ2 * g bQ2 + occ q bQ3 * g bQ3 + occ q bQ4 * g bQ4 + occ q bQ5 * g bQ5 + occ q bQ6 * g bQ6 + occ q bQ7 * g bQ7 + occ q bQ8 * g bQ8 + occ q bQ9 * g bQ9 + occ q bQ10 * g bQ10 + occ q bQ11 * g bQ11 + occ q bQ12 * g bQ12 + occ q bQ13 * g bQ13 + occ q bQ14 * g bQ14 + occ q bQ15 * g bQ15 + occ q bQ16 * g bQ16 := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hn : bQ0 ≠ bQ1 ∧ bQ0 ≠ bQ2 ∧ bQ0 ≠ bQ3 ∧ bQ0 ≠ bQ4 ∧ bQ0 ≠ bQ5 ∧ bQ0 ≠ bQ6 ∧ bQ0 ≠ bQ7 ∧ bQ0 ≠ bQ8 ∧ bQ0 ≠ bQ9 ∧ bQ0 ≠ bQ10 ∧ bQ0 ≠ bQ11 ∧ bQ0 ≠ bQ12 ∧ bQ0 ≠ bQ13 ∧ bQ0 ≠ bQ14 ∧ bQ0 ≠ bQ15 ∧ bQ0 ≠ bQ16 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15⟩ := hn
    simp [occ, *]
  · have hn : bQ1 ≠ bQ0 ∧ bQ1 ≠ bQ2 ∧ bQ1 ≠ bQ3 ∧ bQ1 ≠ bQ4 ∧ bQ1 ≠ bQ5 ∧ bQ1 ≠ bQ6 ∧ bQ1 ≠ bQ7 ∧ bQ1 ≠ bQ8 ∧ bQ1 ≠ bQ9 ∧ bQ1 ≠ bQ10 ∧ bQ1 ≠ bQ11 ∧ bQ1 ≠ bQ12 ∧ bQ1 ≠ bQ13 ∧ bQ1 ≠ bQ14 ∧ bQ1 ≠ bQ15 ∧ bQ1 ≠ bQ16 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15⟩ := hn
    simp [occ, *]
  · have hn : bQ2 ≠ bQ0 ∧ bQ2 ≠ bQ1 ∧ bQ2 ≠ bQ3 ∧ bQ2 ≠ bQ4 ∧ bQ2 ≠ bQ5 ∧ bQ2 ≠ bQ6 ∧ bQ2 ≠ bQ7 ∧ bQ2 ≠ bQ8 ∧ bQ2 ≠ bQ9 ∧ bQ2 ≠ bQ10 ∧ bQ2 ≠ bQ11 ∧ bQ2 ≠ bQ12 ∧ bQ2 ≠ bQ13 ∧ bQ2 ≠ bQ14 ∧ bQ2 ≠ bQ15 ∧ bQ2 ≠ bQ16 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15⟩ := hn
    simp [occ, *]
  · have hn : bQ3 ≠ bQ0 ∧ bQ3 ≠ bQ1 ∧ bQ3 ≠ bQ2 ∧ bQ3 ≠ bQ4 ∧ bQ3 ≠ bQ5 ∧ bQ3 ≠ bQ6 ∧ bQ3 ≠ bQ7 ∧ bQ3 ≠ bQ8 ∧ bQ3 ≠ bQ9 ∧ bQ3 ≠ bQ10 ∧ bQ3 ≠ bQ11 ∧ bQ3 ≠ bQ12 ∧ bQ3 ≠ bQ13 ∧ bQ3 ≠ bQ14 ∧ bQ3 ≠ bQ15 ∧ bQ3 ≠ bQ16 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15⟩ := hn
    simp [occ, *]
  · have hn : bQ4 ≠ bQ0 ∧ bQ4 ≠ bQ1 ∧ bQ4 ≠ bQ2 ∧ bQ4 ≠ bQ3 ∧ bQ4 ≠ bQ5 ∧ bQ4 ≠ bQ6 ∧ bQ4 ≠ bQ7 ∧ bQ4 ≠ bQ8 ∧ bQ4 ≠ bQ9 ∧ bQ4 ≠ bQ10 ∧ bQ4 ≠ bQ11 ∧ bQ4 ≠ bQ12 ∧ bQ4 ≠ bQ13 ∧ bQ4 ≠ bQ14 ∧ bQ4 ≠ bQ15 ∧ bQ4 ≠ bQ16 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15⟩ := hn
    simp [occ, *]
  · have hn : bQ5 ≠ bQ0 ∧ bQ5 ≠ bQ1 ∧ bQ5 ≠ bQ2 ∧ bQ5 ≠ bQ3 ∧ bQ5 ≠ bQ4 ∧ bQ5 ≠ bQ6 ∧ bQ5 ≠ bQ7 ∧ bQ5 ≠ bQ8 ∧ bQ5 ≠ bQ9 ∧ bQ5 ≠ bQ10 ∧ bQ5 ≠ bQ11 ∧ bQ5 ≠ bQ12 ∧ bQ5 ≠ bQ13 ∧ bQ5 ≠ bQ14 ∧ bQ5 ≠ bQ15 ∧ bQ5 ≠ bQ16 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15⟩ := hn
    simp [occ, *]
  · have hn : bQ6 ≠ bQ0 ∧ bQ6 ≠ bQ1 ∧ bQ6 ≠ bQ2 ∧ bQ6 ≠ bQ3 ∧ bQ6 ≠ bQ4 ∧ bQ6 ≠ bQ5 ∧ bQ6 ≠ bQ7 ∧ bQ6 ≠ bQ8 ∧ bQ6 ≠ bQ9 ∧ bQ6 ≠ bQ10 ∧ bQ6 ≠ bQ11 ∧ bQ6 ≠ bQ12 ∧ bQ6 ≠ bQ13 ∧ bQ6 ≠ bQ14 ∧ bQ6 ≠ bQ15 ∧ bQ6 ≠ bQ16 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15⟩ := hn
    simp [occ, *]
  · have hn : bQ7 ≠ bQ0 ∧ bQ7 ≠ bQ1 ∧ bQ7 ≠ bQ2 ∧ bQ7 ≠ bQ3 ∧ bQ7 ≠ bQ4 ∧ bQ7 ≠ bQ5 ∧ bQ7 ≠ bQ6 ∧ bQ7 ≠ bQ8 ∧ bQ7 ≠ bQ9 ∧ bQ7 ≠ bQ10 ∧ bQ7 ≠ bQ11 ∧ bQ7 ≠ bQ12 ∧ bQ7 ≠ bQ13 ∧ bQ7 ≠ bQ14 ∧ bQ7 ≠ bQ15 ∧ bQ7 ≠ bQ16 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15⟩ := hn
    simp [occ, *]
  · have hn : bQ8 ≠ bQ0 ∧ bQ8 ≠ bQ1 ∧ bQ8 ≠ bQ2 ∧ bQ8 ≠ bQ3 ∧ bQ8 ≠ bQ4 ∧ bQ8 ≠ bQ5 ∧ bQ8 ≠ bQ6 ∧ bQ8 ≠ bQ7 ∧ bQ8 ≠ bQ9 ∧ bQ8 ≠ bQ10 ∧ bQ8 ≠ bQ11 ∧ bQ8 ≠ bQ12 ∧ bQ8 ≠ bQ13 ∧ bQ8 ≠ bQ14 ∧ bQ8 ≠ bQ15 ∧ bQ8 ≠ bQ16 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15⟩ := hn
    simp [occ, *]
  · have hn : bQ9 ≠ bQ0 ∧ bQ9 ≠ bQ1 ∧ bQ9 ≠ bQ2 ∧ bQ9 ≠ bQ3 ∧ bQ9 ≠ bQ4 ∧ bQ9 ≠ bQ5 ∧ bQ9 ≠ bQ6 ∧ bQ9 ≠ bQ7 ∧ bQ9 ≠ bQ8 ∧ bQ9 ≠ bQ10 ∧ bQ9 ≠ bQ11 ∧ bQ9 ≠ bQ12 ∧ bQ9 ≠ bQ13 ∧ bQ9 ≠ bQ14 ∧ bQ9 ≠ bQ15 ∧ bQ9 ≠ bQ16 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15⟩ := hn
    simp [occ, *]
  · have hn : bQ10 ≠ bQ0 ∧ bQ10 ≠ bQ1 ∧ bQ10 ≠ bQ2 ∧ bQ10 ≠ bQ3 ∧ bQ10 ≠ bQ4 ∧ bQ10 ≠ bQ5 ∧ bQ10 ≠ bQ6 ∧ bQ10 ≠ bQ7 ∧ bQ10 ≠ bQ8 ∧ bQ10 ≠ bQ9 ∧ bQ10 ≠ bQ11 ∧ bQ10 ≠ bQ12 ∧ bQ10 ≠ bQ13 ∧ bQ10 ≠ bQ14 ∧ bQ10 ≠ bQ15 ∧ bQ10 ≠ bQ16 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15⟩ := hn
    simp [occ, *]
  · have hn : bQ11 ≠ bQ0 ∧ bQ11 ≠ bQ1 ∧ bQ11 ≠ bQ2 ∧ bQ11 ≠ bQ3 ∧ bQ11 ≠ bQ4 ∧ bQ11 ≠ bQ5 ∧ bQ11 ≠ bQ6 ∧ bQ11 ≠ bQ7 ∧ bQ11 ≠ bQ8 ∧ bQ11 ≠ bQ9 ∧ bQ11 ≠ bQ10 ∧ bQ11 ≠ bQ12 ∧ bQ11 ≠ bQ13 ∧ bQ11 ≠ bQ14 ∧ bQ11 ≠ bQ15 ∧ bQ11 ≠ bQ16 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15⟩ := hn
    simp [occ, *]
  · have hn : bQ12 ≠ bQ0 ∧ bQ12 ≠ bQ1 ∧ bQ12 ≠ bQ2 ∧ bQ12 ≠ bQ3 ∧ bQ12 ≠ bQ4 ∧ bQ12 ≠ bQ5 ∧ bQ12 ≠ bQ6 ∧ bQ12 ≠ bQ7 ∧ bQ12 ≠ bQ8 ∧ bQ12 ≠ bQ9 ∧ bQ12 ≠ bQ10 ∧ bQ12 ≠ bQ11 ∧ bQ12 ≠ bQ13 ∧ bQ12 ≠ bQ14 ∧ bQ12 ≠ bQ15 ∧ bQ12 ≠ bQ16 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15⟩ := hn
    simp [occ, *]
  · have hn : bQ13 ≠ bQ0 ∧ bQ13 ≠ bQ1 ∧ bQ13 ≠ bQ2 ∧ bQ13 ≠ bQ3 ∧ bQ13 ≠ bQ4 ∧ bQ13 ≠ bQ5 ∧ bQ13 ≠ bQ6 ∧ bQ13 ≠ bQ7 ∧ bQ13 ≠ bQ8 ∧ bQ13 ≠ bQ9 ∧ bQ13 ≠ bQ10 ∧ bQ13 ≠ bQ11 ∧ bQ13 ≠ bQ12 ∧ bQ13 ≠ bQ14 ∧ bQ13 ≠ bQ15 ∧ bQ13 ≠ bQ16 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15⟩ := hn
    simp [occ, *]
  · have hn : bQ14 ≠ bQ0 ∧ bQ14 ≠ bQ1 ∧ bQ14 ≠ bQ2 ∧ bQ14 ≠ bQ3 ∧ bQ14 ≠ bQ4 ∧ bQ14 ≠ bQ5 ∧ bQ14 ≠ bQ6 ∧ bQ14 ≠ bQ7 ∧ bQ14 ≠ bQ8 ∧ bQ14 ≠ bQ9 ∧ bQ14 ≠ bQ10 ∧ bQ14 ≠ bQ11 ∧ bQ14 ≠ bQ12 ∧ bQ14 ≠ bQ13 ∧ bQ14 ≠ bQ15 ∧ bQ14 ≠ bQ16 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15⟩ := hn
    simp [occ, *]
  · have hn : bQ15 ≠ bQ0 ∧ bQ15 ≠ bQ1 ∧ bQ15 ≠ bQ2 ∧ bQ15 ≠ bQ3 ∧ bQ15 ≠ bQ4 ∧ bQ15 ≠ bQ5 ∧ bQ15 ≠ bQ6 ∧ bQ15 ≠ bQ7 ∧ bQ15 ≠ bQ8 ∧ bQ15 ≠ bQ9 ∧ bQ15 ≠ bQ10 ∧ bQ15 ≠ bQ11 ∧ bQ15 ≠ bQ12 ∧ bQ15 ≠ bQ13 ∧ bQ15 ≠ bQ14 ∧ bQ15 ≠ bQ16 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15⟩ := hn
    simp [occ, *]
  · have hn : bQ16 ≠ bQ0 ∧ bQ16 ≠ bQ1 ∧ bQ16 ≠ bQ2 ∧ bQ16 ≠ bQ3 ∧ bQ16 ≠ bQ4 ∧ bQ16 ≠ bQ5 ∧ bQ16 ≠ bQ6 ∧ bQ16 ≠ bQ7 ∧ bQ16 ≠ bQ8 ∧ bQ16 ≠ bQ9 ∧ bQ16 ≠ bQ10 ∧ bQ16 ≠ bQ11 ∧ bQ16 ≠ bQ12 ∧ bQ16 ≠ bQ13 ∧ bQ16 ≠ bQ14 ∧ bQ16 ≠ bQ15 := by decide +kernel
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15⟩ := hn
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
    0 ≤ pop G (profileOf c vs i) bQ8 ∧
    0 ≤ pop G (profileOf c vs i) bQ9 ∧
    0 ≤ pop G (profileOf c vs i) bQ10 ∧
    0 ≤ pop G (profileOf c vs i) bQ11 ∧
    0 ≤ pop G (profileOf c vs i) bQ12 ∧
    0 ≤ pop G (profileOf c vs i) bQ13 ∧
    0 ≤ pop G (profileOf c vs i) bQ14 ∧
    0 ≤ pop G (profileOf c vs i) bQ15 ∧
    0 ≤ pop G (profileOf c vs i) bQ16 ∧
    pop G (profileOf c vs i) bQ0 * 1 + pop G (profileOf c vs i) bQ1 * 1 + pop G (profileOf c vs i) bQ2 * 1 + pop G (profileOf c vs i) bQ3 * 1 + pop G (profileOf c vs i) bQ4 * 1 + pop G (profileOf c vs i) bQ5 * 1 + pop G (profileOf c vs i) bQ6 * 1 + pop G (profileOf c vs i) bQ7 * 1 + pop G (profileOf c vs i) bQ8 * 1 + pop G (profileOf c vs i) bQ9 * 1 + pop G (profileOf c vs i) bQ10 * 1 + pop G (profileOf c vs i) bQ11 * 1 + pop G (profileOf c vs i) bQ12 * 1 + pop G (profileOf c vs i) bQ13 * 1 + pop G (profileOf c vs i) bQ14 * 1 + pop G (profileOf c vs i) bQ15 * 1 + pop G (profileOf c vs i) bQ16 * 1 = 6 ∧
    pop G (profileOf c vs i) bQ0 * 0 + pop G (profileOf c vs i) bQ1 * 0 + pop G (profileOf c vs i) bQ2 * 0 + pop G (profileOf c vs i) bQ3 * 0 + pop G (profileOf c vs i) bQ4 * 0 + pop G (profileOf c vs i) bQ5 * 0 + pop G (profileOf c vs i) bQ6 * 0 + pop G (profileOf c vs i) bQ7 * 0 + pop G (profileOf c vs i) bQ8 * 0 + pop G (profileOf c vs i) bQ9 * 0 + pop G (profileOf c vs i) bQ10 * 0 + pop G (profileOf c vs i) bQ11 * 0 + pop G (profileOf c vs i) bQ12 * 1 + pop G (profileOf c vs i) bQ13 * 1 + pop G (profileOf c vs i) bQ14 * 1 + pop G (profileOf c vs i) bQ15 * 1 + pop G (profileOf c vs i) bQ16 * 1 = 2 ∧
    pop G (profileOf c vs i) bQ0 * 0 + pop G (profileOf c vs i) bQ1 * 0 + pop G (profileOf c vs i) bQ2 * 1 + pop G (profileOf c vs i) bQ3 * 0 + pop G (profileOf c vs i) bQ4 * 1 + pop G (profileOf c vs i) bQ5 * 0 + pop G (profileOf c vs i) bQ6 * 1 + pop G (profileOf c vs i) bQ7 * 0 + pop G (profileOf c vs i) bQ8 * 1 + pop G (profileOf c vs i) bQ9 * 1 + pop G (profileOf c vs i) bQ10 * 0 + pop G (profileOf c vs i) bQ11 * 1 + pop G (profileOf c vs i) bQ12 * 0 + pop G (profileOf c vs i) bQ13 * 0 + pop G (profileOf c vs i) bQ14 * 0 + pop G (profileOf c vs i) bQ15 * 0 + pop G (profileOf c vs i) bQ16 * 0 = 2 ∧
    pop G (profileOf c vs i) bQ0 * 2 + pop G (profileOf c vs i) bQ1 * 2 + pop G (profileOf c vs i) bQ2 * 1 + pop G (profileOf c vs i) bQ3 * 1 + pop G (profileOf c vs i) bQ4 * 2 + pop G (profileOf c vs i) bQ5 * 2 + pop G (profileOf c vs i) bQ6 * 2 + pop G (profileOf c vs i) bQ7 * 2 + pop G (profileOf c vs i) bQ8 * 1 + pop G (profileOf c vs i) bQ9 * 2 + pop G (profileOf c vs i) bQ10 * 2 + pop G (profileOf c vs i) bQ11 * 2 + pop G (profileOf c vs i) bQ12 * 2 + pop G (profileOf c vs i) bQ13 * 2 + pop G (profileOf c vs i) bQ14 * 1 + pop G (profileOf c vs i) bQ15 * 2 + pop G (profileOf c vs i) bQ16 * 2 = 10 ∧
    pop G (profileOf c vs i) bQ0 * 1 + pop G (profileOf c vs i) bQ1 * 0 + pop G (profileOf c vs i) bQ2 * 1 + pop G (profileOf c vs i) bQ3 * 1 + pop G (profileOf c vs i) bQ4 * 1 + pop G (profileOf c vs i) bQ5 * 1 + pop G (profileOf c vs i) bQ6 * 0 + pop G (profileOf c vs i) bQ7 * 0 + pop G (profileOf c vs i) bQ8 * 1 + pop G (profileOf c vs i) bQ9 * 1 + pop G (profileOf c vs i) bQ10 * 1 + pop G (profileOf c vs i) bQ11 * 1 + pop G (profileOf c vs i) bQ12 * 1 + pop G (profileOf c vs i) bQ13 * 0 + pop G (profileOf c vs i) bQ14 * 1 + pop G (profileOf c vs i) bQ15 * 1 + pop G (profileOf c vs i) bQ16 * 0 = 4 ∧
    pop G (profileOf c vs i) bQ0 * 0 + pop G (profileOf c vs i) bQ1 * 0 + pop G (profileOf c vs i) bQ2 * 0 + pop G (profileOf c vs i) bQ3 * 0 + pop G (profileOf c vs i) bQ4 * 1 + pop G (profileOf c vs i) bQ5 * 1 + pop G (profileOf c vs i) bQ6 * 1 + pop G (profileOf c vs i) bQ7 * 1 + pop G (profileOf c vs i) bQ8 * 1 + pop G (profileOf c vs i) bQ9 * 0 + pop G (profileOf c vs i) bQ10 * 0 + pop G (profileOf c vs i) bQ11 * 1 + pop G (profileOf c vs i) bQ12 * 0 + pop G (profileOf c vs i) bQ13 * 0 + pop G (profileOf c vs i) bQ14 * 0 + pop G (profileOf c vs i) bQ15 * 1 + pop G (profileOf c vs i) bQ16 * 1 = 3 ∧
    pop G (profileOf c vs i) bQ0 * 1 + pop G (profileOf c vs i) bQ1 * 1 + pop G (profileOf c vs i) bQ2 * 1 + pop G (profileOf c vs i) bQ3 * 1 + pop G (profileOf c vs i) bQ4 * 1 + pop G (profileOf c vs i) bQ5 * 1 + pop G (profileOf c vs i) bQ6 * 1 + pop G (profileOf c vs i) bQ7 * 1 + pop G (profileOf c vs i) bQ8 * 1 + pop G (profileOf c vs i) bQ9 * 0 + pop G (profileOf c vs i) bQ10 * 0 + pop G (profileOf c vs i) bQ11 * 0 + pop G (profileOf c vs i) bQ12 * 1 + pop G (profileOf c vs i) bQ13 * 1 + pop G (profileOf c vs i) bQ14 * 1 + pop G (profileOf c vs i) bQ15 * 1 + pop G (profileOf c vs i) bQ16 * 1 = 5 := by
  have aux (g : List ℤ → ℤ) : (∑ x ∈ G, g (profileOf c vs i x)) =
      pop G (profileOf c vs i) bQ0 * g bQ0 + pop G (profileOf c vs i) bQ1 * g bQ1 + pop G (profileOf c vs i) bQ2 * g bQ2 + pop G (profileOf c vs i) bQ3 * g bQ3 + pop G (profileOf c vs i) bQ4 * g bQ4 + pop G (profileOf c vs i) bQ5 * g bQ5 + pop G (profileOf c vs i) bQ6 * g bQ6 + pop G (profileOf c vs i) bQ7 * g bQ7 + pop G (profileOf c vs i) bQ8 * g bQ8 + pop G (profileOf c vs i) bQ9 * g bQ9 + pop G (profileOf c vs i) bQ10 * g bQ10 + pop G (profileOf c vs i) bQ11 * g bQ11 + pop G (profileOf c vs i) bQ12 * g bQ12 + pop G (profileOf c vs i) bQ13 * g bQ13 + pop G (profileOf c vs i) bQ14 * g bQ14 + pop G (profileOf c vs i) bQ15 * g bQ15 + pop G (profileOf c vs i) bQ16 * g bQ16 := by
    simp only [pop,sum_mul,← sum_add_distrib]
    apply sum_congr rfl; intro x hx
    exact bexpand _ g (brow h hm hx)
  simp only [vs,ms,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hm
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11⟩ := hm
  refine ⟨popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, popNN _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e := aux (fun _ => 1)
    rw [sum_const,nsmul_eq_mul,h.size,mul_one] at e; exact e.symm
  · have e := h.usage ⟨1,0,0,0,1⟩
    rw [m9] at e
    exact (aux (fun v => v.tail.tail.tail.tail.tail.tail.tail.tail.tail.headD 0)).symm.trans e
  · have e := h.usage ⟨1,0,0,0,2⟩
    rw [m10] at e
    exact (aux (fun v => v.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.headD 0)).symm.trans e
  · have e := h.usage ⟨0,1,0,0,5⟩
    rw [m3] at e
    exact (aux (fun v => v.tail.tail.tail.headD 0)).symm.trans e
  · have e := h.usage ⟨0,1,1,0,4⟩
    rw [m5] at e
    exact (aux (fun v => v.tail.tail.tail.tail.tail.headD 0)).symm.trans e
  · have e := h.usage ⟨0,0,2,1,3⟩
    rw [m2] at e
    exact (aux (fun v => v.tail.tail.headD 0)).symm.trans e
  · have e := h.usage ⟨0,1,1,0,5⟩
    rw [m6] at e
    exact (aux (fun v => v.tail.tail.tail.tail.tail.tail.headD 0)).symm.trans e
end A21L45.Energy.C20
