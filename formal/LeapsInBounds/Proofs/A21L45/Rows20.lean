import LeapsInBounds.Proofs.A21L45.Cut20
import LeapsInBounds.Proofs.A21L45.Groups

namespace A21L45.Energy.C20
open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 6500000

theorem klist (vec : List ℤ) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 : ℤ)
    (hp : vec = [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11])
    (_h0 : 0 ≤ q0 ∧ q0 ≤ 4 ∧ q0 ≤ 4 * 0 ∧ 4 - q0 ≤ 4 * (2 - 0))
    (_h1 : 0 ≤ q1 ∧ q1 ≤ 1 ∧ q1 ≤ 1 * 0 ∧ 1 - q1 ≤ 1 * (2 - 0))
    (_h2 : 0 ≤ q2 ∧ q2 ≤ 1 ∧ q2 ≤ 1 * 0 ∧ 1 - q2 ≤ 1 * (2 - 0))
    (_h3 : 0 ≤ q3 ∧ q3 ≤ 2 ∧ q3 ≤ 2 * 1 ∧ 2 - q3 ≤ 2 * (2 - 1))
    (_h4 : 0 ≤ q4 ∧ q4 ≤ 4 ∧ q4 ≤ 4 * 1 ∧ 4 - q4 ≤ 4 * (2 - 1))
    (_h5 : 0 ≤ q5 ∧ q5 ≤ 1 ∧ q5 ≤ 1 * 1 ∧ 1 - q5 ≤ 1 * (2 - 1))
    (_h6 : 0 ≤ q6 ∧ q6 ≤ 1 ∧ q6 ≤ 1 * 1 ∧ 1 - q6 ≤ 1 * (2 - 1))
    (_h7 : 0 ≤ q7 ∧ q7 ≤ 1 ∧ q7 ≤ 1 * 1 ∧ 1 - q7 ≤ 1 * (2 - 1))
    (_h8 : 0 ≤ q8 ∧ q8 ≤ 1 ∧ q8 ≤ 1 * 1 ∧ 1 - q8 ≤ 1 * (2 - 1))
    (_h9 : 0 ≤ q9 ∧ q9 ≤ 2 ∧ q9 ≤ 2 * 0 ∧ 2 - q9 ≤ 2 * (2 - 0))
    (_h10 : 0 ≤ q10 ∧ q10 ≤ 1 ∧ q10 ≤ 1 * 0 ∧ 1 - q10 ≤ 1 * (2 - 0))
    (_h11 : 0 ≤ q11 ∧ q11 ≤ 2 ∧ q11 ≤ 2 * 0 ∧ 2 - q11 ≤ 2 * (2 - 0))
    (_e0 : q0 * 1 + (q1 * 1 + (q2 * 1 + (q3 * 1 + (q4 * 1 + (q5 * 1 + (q6 * 1 + (q7 * 1 + (q8 * 1 + (q9 * 1 + (q10 * 1 + (q11 * 1 + 0))))))))))) = 5)
    (_e1 : q0 * 0 + (q1 * 0 + (q2 * 0 + (q3 * 0 + (q4 * 0 + (q5 * 0 + (q6 * 0 + (q7 * 0 + (q8 * 0 + (q9 * 1 + (q10 * 1 + (q11 * 1 + 0))))))))))) = 0)
    (_e2 : q0 * 0 + (q1 * 0 + (q2 * 0 + (q3 * 1 + (q4 * 1 + (q5 * 1 + (q6 * 1 + (q7 * 1 + (q8 * 1 + (q9 * 0 + (q10 * 0 + (q11 * 0 + 0))))))))))) = 5)
    (_e3 : q0 * 1 + (q1 * 2 + (q2 * 2 + (q3 * 0 + (q4 * 0 + (q5 * 1 + (q6 * 1 + (q7 * 1 + (q8 * 1 + (q9 * 0 + (q10 * 0 + (q11 * 1 + 0))))))))))) = 2)
    (_e4 : q0 * 1 + (q1 * 0 + (q2 * 1 + (q3 * 0 + (q4 * 1 + (q5 * 0 + (q6 * 0 + (q7 * 1 + (q8 * 1 + (q9 * 0 + (q10 * 0 + (q11 * 0 + 0))))))))))) = 3)
    (_e5 : q0 * 4 + (q1 * 5 + (q2 * 3 + (q3 * 5 + (q4 * 3 + (q5 * 4 + (q6 * 5 + (q7 * 2 + (q8 * 3 + (q9 * 1 + (q10 * 2 + (q11 * 1 + 0))))))))))) = 18)
    : vec = kQ0 ∨ vec = kQ1 ∨ vec = kQ2 ∨ vec = kQ3 := by
  have finite : ∀ (t7 t8 : Bool),
      let q7 : ℤ := t7.toNat
      let q8 : ℤ := t8.toNat
      let q0 : ℤ := 0
      let q1 : ℤ := 0
      let q2 : ℤ := 0
      let q3 : ℤ := 0 + q7 + q8
      let q4 : ℤ := 3 - q7 - q8
      let q5 : ℤ := 1 - q7
      let q6 : ℤ := 1 - q8
      let q9 : ℤ := 0
      let q10 : ℤ := 0
      let q11 : ℤ := 0
      let y : List ℤ := [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11]
      ((0 ≤ q0 ∧ q0 ≤ 4) ∧ (0 ≤ q1 ∧ q1 ≤ 1) ∧ (0 ≤ q2 ∧ q2 ≤ 1) ∧ (0 ≤ q3 ∧ q3 ≤ 2) ∧ (0 ≤ q4 ∧ q4 ≤ 4) ∧ (0 ≤ q5 ∧ q5 ≤ 1) ∧ (0 ≤ q6 ∧ q6 ≤ 1) ∧ (0 ≤ q9 ∧ q9 ≤ 2) ∧ (0 ≤ q10 ∧ q10 ≤ 1) ∧ (0 ≤ q11 ∧ q11 ≤ 2)) →
        y = kQ0 ∨ y = kQ1 ∨ y = kQ2 ∨ y = kQ3 := by decide +kernel
  have p0 : q0 = 0 := by omega
  have p1 : q1 = 0 := by omega
  have p2 : q2 = 0 := by omega
  have p3 : q3 = 0 + q7 + q8 := by omega
  have p4 : q4 = 3 - q7 - q8 := by omega
  have p5 : q5 = 1 - q7 := by omega
  have p6 : q6 = 1 - q8 := by omega
  have p9 : q9 = 0 := by omega
  have p10 : q10 = 0 := by omega
  have p11 : q11 = 0 := by omega
  have bounds : (0 ≤ q0 ∧ q0 ≤ 4) ∧ (0 ≤ q1 ∧ q1 ≤ 1) ∧ (0 ≤ q2 ∧ q2 ≤ 1) ∧ (0 ≤ q3 ∧ q3 ≤ 2) ∧ (0 ≤ q4 ∧ q4 ≤ 4) ∧ (0 ≤ q5 ∧ q5 ≤ 1) ∧ (0 ≤ q6 ∧ q6 ≤ 1) ∧ (0 ≤ q9 ∧ q9 ≤ 2) ∧ (0 ≤ q10 ∧ q10 ≤ 1) ∧ (0 ≤ q11 ∧ q11 ≤ 2) := ⟨⟨_h0.1,_h0.2.1⟩,⟨_h1.1,_h1.2.1⟩,⟨_h2.1,_h2.2.1⟩,⟨_h3.1,_h3.2.1⟩,⟨_h4.1,_h4.2.1⟩,⟨_h5.1,_h5.2.1⟩,⟨_h6.1,_h6.2.1⟩,⟨_h9.1,_h9.2.1⟩,⟨_h10.1,_h10.2.1⟩,⟨_h11.1,_h11.2.1⟩⟩
  obtain ⟨t7,r7⟩ : ∃ t : Bool, q7 = (t.toNat : ℤ) := by
    rcases (show q7 = 0 ∨ q7 = 1 by omega) with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  obtain ⟨t8,r8⟩ : ∃ t : Bool, q8 = (t.toNat : ℤ) := by
    rcases (show q8 = 0 ∨ q8 = 1 by omega) with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  rw [hp]
  simp only [p0,p1,p2,p3,p4,p5,p6,p9,p10,p11,r7,r8] at bounds ⊢
  exact finite t7 t8 bounds

theorem krow {i : Word} {c : Cells} {G : Finset Word} (h : Group i c G Cell.v 2 16 ⟨0,5,2,3,18⟩)
    (hm : vs.map (freq c) = ms) {x : Word} (hx : x ∈ G) :
    (profileOf c vs i x) = kQ0 ∨ (profileOf c vs i x) = kQ1 ∨ (profileOf c vs i x) = kQ2 ∨ (profileOf c vs i x) = kQ3 := by
  have hc := cover distinct hm (by decide +kernel)
  simp only [vs,ms,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hm
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11⟩ := hm
  have e0 := weight c (agree i x) vs distinct hc (fun _ => 1)
  have g : (∑ z, agree i x z * 1) = 5 := by simp [agrSize,h.anchor x hx]
  rw [g] at e0
  have e1 := weight c (agree i x) vs distinct hc Cell.s
  rw [h.s x hx] at e1
  have e2 := weight c (agree i x) vs distinct hc Cell.v
  rw [h.v x hx] at e2
  have e3 := weight c (agree i x) vs distinct hc Cell.a
  rw [h.a x hx] at e3
  have e4 := weight c (agree i x) vs distinct hc Cell.w
  rw [h.w x hx] at e4
  have e5 := weight c (agree i x) vs distinct hc Cell.b
  rw [h.b x hx] at e5
  simp only [vs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at e0 e1 e2 e3 e4 e5
  have z0 := h.box hx ⟨0,0,1,1,4⟩
  rw [m0] at z0
  have z1 := h.box hx ⟨0,0,2,0,5⟩
  rw [m1] at z1
  have z2 := h.box hx ⟨0,0,2,1,3⟩
  rw [m2] at z2
  have z3 := h.box hx ⟨0,1,0,0,5⟩
  rw [m3] at z3
  have z4 := h.box hx ⟨0,1,0,1,3⟩
  rw [m4] at z4
  have z5 := h.box hx ⟨0,1,1,0,4⟩
  rw [m5] at z5
  have z6 := h.box hx ⟨0,1,1,0,5⟩
  rw [m6] at z6
  have z7 := h.box hx ⟨0,1,1,1,2⟩
  rw [m7] at z7
  have z8 := h.box hx ⟨0,1,1,1,3⟩
  rw [m8] at z8
  have z9 := h.box hx ⟨1,0,0,0,1⟩
  rw [m9] at z9
  have z10 := h.box hx ⟨1,0,0,0,2⟩
  rw [m10] at z10
  have z11 := h.box hx ⟨1,0,1,0,1⟩
  rw [m11] at z11
  exact klist (profileOf c vs i x) (part c (agree i x) ⟨0,0,1,1,4⟩) (part c (agree i x) ⟨0,0,2,0,5⟩) (part c (agree i x) ⟨0,0,2,1,3⟩) (part c (agree i x) ⟨0,1,0,0,5⟩) (part c (agree i x) ⟨0,1,0,1,3⟩) (part c (agree i x) ⟨0,1,1,0,4⟩) (part c (agree i x) ⟨0,1,1,0,5⟩) (part c (agree i x) ⟨0,1,1,1,2⟩) (part c (agree i x) ⟨0,1,1,1,3⟩) (part c (agree i x) ⟨1,0,0,0,1⟩) (part c (agree i x) ⟨1,0,0,0,2⟩) (part c (agree i x) ⟨1,0,1,0,1⟩) rfl z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 e0 e1 e2 e3 e4 e5

theorem alist (vec : List ℤ) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 : ℤ)
    (hp : vec = [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11])
    (_h0 : 0 ≤ q0 ∧ q0 ≤ 4 ∧ q0 ≤ 4 * 1 ∧ 4 - q0 ≤ 4 * (2 - 1))
    (_h1 : 0 ≤ q1 ∧ q1 ≤ 1 ∧ q1 ≤ 1 * 2 ∧ 1 - q1 ≤ 1 * (2 - 2))
    (_h2 : 0 ≤ q2 ∧ q2 ≤ 1 ∧ q2 ≤ 1 * 2 ∧ 1 - q2 ≤ 1 * (2 - 2))
    (_h3 : 0 ≤ q3 ∧ q3 ≤ 2 ∧ q3 ≤ 2 * 0 ∧ 2 - q3 ≤ 2 * (2 - 0))
    (_h4 : 0 ≤ q4 ∧ q4 ≤ 4 ∧ q4 ≤ 4 * 0 ∧ 4 - q4 ≤ 4 * (2 - 0))
    (_h5 : 0 ≤ q5 ∧ q5 ≤ 1 ∧ q5 ≤ 1 * 1 ∧ 1 - q5 ≤ 1 * (2 - 1))
    (_h6 : 0 ≤ q6 ∧ q6 ≤ 1 ∧ q6 ≤ 1 * 1 ∧ 1 - q6 ≤ 1 * (2 - 1))
    (_h7 : 0 ≤ q7 ∧ q7 ≤ 1 ∧ q7 ≤ 1 * 1 ∧ 1 - q7 ≤ 1 * (2 - 1))
    (_h8 : 0 ≤ q8 ∧ q8 ≤ 1 ∧ q8 ≤ 1 * 1 ∧ 1 - q8 ≤ 1 * (2 - 1))
    (_h9 : 0 ≤ q9 ∧ q9 ≤ 2 ∧ q9 ≤ 2 * 0 ∧ 2 - q9 ≤ 2 * (2 - 0))
    (_h10 : 0 ≤ q10 ∧ q10 ≤ 1 ∧ q10 ≤ 1 * 0 ∧ 1 - q10 ≤ 1 * (2 - 0))
    (_h11 : 0 ≤ q11 ∧ q11 ≤ 2 ∧ q11 ≤ 2 * 1 ∧ 2 - q11 ≤ 2 * (2 - 1))
    (_e0 : q0 * 1 + (q1 * 1 + (q2 * 1 + (q3 * 1 + (q4 * 1 + (q5 * 1 + (q6 * 1 + (q7 * 1 + (q8 * 1 + (q9 * 1 + (q10 * 1 + (q11 * 1 + 0))))))))))) = 7)
    (_e1 : q0 * 0 + (q1 * 0 + (q2 * 0 + (q3 * 0 + (q4 * 0 + (q5 * 0 + (q6 * 0 + (q7 * 0 + (q8 * 0 + (q9 * 1 + (q10 * 1 + (q11 * 1 + 0))))))))))) = 1)
    (_e2 : q0 * 0 + (q1 * 0 + (q2 * 0 + (q3 * 1 + (q4 * 1 + (q5 * 1 + (q6 * 1 + (q7 * 1 + (q8 * 1 + (q9 * 0 + (q10 * 0 + (q11 * 0 + 0))))))))))) = 2)
    (_e3 : q0 * 1 + (q1 * 2 + (q2 * 2 + (q3 * 0 + (q4 * 0 + (q5 * 1 + (q6 * 1 + (q7 * 1 + (q8 * 1 + (q9 * 0 + (q10 * 0 + (q11 * 1 + 0))))))))))) = 9)
    (_e4 : q0 * 1 + (q1 * 0 + (q2 * 1 + (q3 * 0 + (q4 * 1 + (q5 * 0 + (q6 * 0 + (q7 * 1 + (q8 * 1 + (q9 * 0 + (q10 * 0 + (q11 * 0 + 0))))))))))) = 4)
    (_e5 : q0 * 4 + (q1 * 5 + (q2 * 3 + (q3 * 5 + (q4 * 3 + (q5 * 4 + (q6 * 5 + (q7 * 2 + (q8 * 3 + (q9 * 1 + (q10 * 2 + (q11 * 1 + 0))))))))))) = 24)
    : vec = aQ0 ∨ vec = aQ1 := by
  have finite : ∀ (t8 : Bool),
      let q8 : ℤ := t8.toNat
      let q0 : ℤ := 2
      let q1 : ℤ := 1
      let q2 : ℤ := 1
      let q3 : ℤ := 0
      let q4 : ℤ := 0
      let q5 : ℤ := 0 + q8
      let q6 : ℤ := 1 - q8
      let q7 : ℤ := 1 - q8
      let q9 : ℤ := 0
      let q10 : ℤ := 0
      let q11 : ℤ := 1
      let y : List ℤ := [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11]
      ((0 ≤ q0 ∧ q0 ≤ 4) ∧ (0 ≤ q1 ∧ q1 ≤ 1) ∧ (0 ≤ q2 ∧ q2 ≤ 1) ∧ (0 ≤ q3 ∧ q3 ≤ 2) ∧ (0 ≤ q4 ∧ q4 ≤ 4) ∧ (0 ≤ q5 ∧ q5 ≤ 1) ∧ (0 ≤ q6 ∧ q6 ≤ 1) ∧ (0 ≤ q7 ∧ q7 ≤ 1) ∧ (0 ≤ q9 ∧ q9 ≤ 2) ∧ (0 ≤ q10 ∧ q10 ≤ 1) ∧ (0 ≤ q11 ∧ q11 ≤ 2)) →
        y = aQ0 ∨ y = aQ1 := by decide +kernel
  have p0 : q0 = 2 := by omega
  have p1 : q1 = 1 := by omega
  have p2 : q2 = 1 := by omega
  have p3 : q3 = 0 := by omega
  have p4 : q4 = 0 := by omega
  have p5 : q5 = 0 + q8 := by omega
  have p6 : q6 = 1 - q8 := by omega
  have p7 : q7 = 1 - q8 := by omega
  have p9 : q9 = 0 := by omega
  have p10 : q10 = 0 := by omega
  have p11 : q11 = 1 := by omega
  have bounds : (0 ≤ q0 ∧ q0 ≤ 4) ∧ (0 ≤ q1 ∧ q1 ≤ 1) ∧ (0 ≤ q2 ∧ q2 ≤ 1) ∧ (0 ≤ q3 ∧ q3 ≤ 2) ∧ (0 ≤ q4 ∧ q4 ≤ 4) ∧ (0 ≤ q5 ∧ q5 ≤ 1) ∧ (0 ≤ q6 ∧ q6 ≤ 1) ∧ (0 ≤ q7 ∧ q7 ≤ 1) ∧ (0 ≤ q9 ∧ q9 ≤ 2) ∧ (0 ≤ q10 ∧ q10 ≤ 1) ∧ (0 ≤ q11 ∧ q11 ≤ 2) := ⟨⟨_h0.1,_h0.2.1⟩,⟨_h1.1,_h1.2.1⟩,⟨_h2.1,_h2.2.1⟩,⟨_h3.1,_h3.2.1⟩,⟨_h4.1,_h4.2.1⟩,⟨_h5.1,_h5.2.1⟩,⟨_h6.1,_h6.2.1⟩,⟨_h7.1,_h7.2.1⟩,⟨_h9.1,_h9.2.1⟩,⟨_h10.1,_h10.2.1⟩,⟨_h11.1,_h11.2.1⟩⟩
  obtain ⟨t8,r8⟩ : ∃ t : Bool, q8 = (t.toNat : ℤ) := by
    rcases (show q8 = 0 ∨ q8 = 1 by omega) with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  rw [hp]
  simp only [p0,p1,p2,p3,p4,p5,p6,p7,p9,p10,p11,r8] at bounds ⊢
  exact finite t8 bounds

theorem arow {i : Word} {c : Cells} {G : Finset Word} (h : Group i c G Cell.a 2 14 ⟨1,2,9,4,24⟩)
    (hm : vs.map (freq c) = ms) {x : Word} (hx : x ∈ G) :
    (profileOf c vs i x) = aQ0 ∨ (profileOf c vs i x) = aQ1 := by
  have hc := cover distinct hm (by decide +kernel)
  simp only [vs,ms,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hm
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11⟩ := hm
  have e0 := weight c (agree i x) vs distinct hc (fun _ => 1)
  have g : (∑ z, agree i x z * 1) = 7 := by simp [agrSize,h.anchor x hx]
  rw [g] at e0
  have e1 := weight c (agree i x) vs distinct hc Cell.s
  rw [h.s x hx] at e1
  have e2 := weight c (agree i x) vs distinct hc Cell.v
  rw [h.v x hx] at e2
  have e3 := weight c (agree i x) vs distinct hc Cell.a
  rw [h.a x hx] at e3
  have e4 := weight c (agree i x) vs distinct hc Cell.w
  rw [h.w x hx] at e4
  have e5 := weight c (agree i x) vs distinct hc Cell.b
  rw [h.b x hx] at e5
  simp only [vs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at e0 e1 e2 e3 e4 e5
  have z0 := h.box hx ⟨0,0,1,1,4⟩
  rw [m0] at z0
  have z1 := h.box hx ⟨0,0,2,0,5⟩
  rw [m1] at z1
  have z2 := h.box hx ⟨0,0,2,1,3⟩
  rw [m2] at z2
  have z3 := h.box hx ⟨0,1,0,0,5⟩
  rw [m3] at z3
  have z4 := h.box hx ⟨0,1,0,1,3⟩
  rw [m4] at z4
  have z5 := h.box hx ⟨0,1,1,0,4⟩
  rw [m5] at z5
  have z6 := h.box hx ⟨0,1,1,0,5⟩
  rw [m6] at z6
  have z7 := h.box hx ⟨0,1,1,1,2⟩
  rw [m7] at z7
  have z8 := h.box hx ⟨0,1,1,1,3⟩
  rw [m8] at z8
  have z9 := h.box hx ⟨1,0,0,0,1⟩
  rw [m9] at z9
  have z10 := h.box hx ⟨1,0,0,0,2⟩
  rw [m10] at z10
  have z11 := h.box hx ⟨1,0,1,0,1⟩
  rw [m11] at z11
  exact alist (profileOf c vs i x) (part c (agree i x) ⟨0,0,1,1,4⟩) (part c (agree i x) ⟨0,0,2,0,5⟩) (part c (agree i x) ⟨0,0,2,1,3⟩) (part c (agree i x) ⟨0,1,0,0,5⟩) (part c (agree i x) ⟨0,1,0,1,3⟩) (part c (agree i x) ⟨0,1,1,0,4⟩) (part c (agree i x) ⟨0,1,1,0,5⟩) (part c (agree i x) ⟨0,1,1,1,2⟩) (part c (agree i x) ⟨0,1,1,1,3⟩) (part c (agree i x) ⟨1,0,0,0,1⟩) (part c (agree i x) ⟨1,0,0,0,2⟩) (part c (agree i x) ⟨1,0,1,0,1⟩) rfl z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 e0 e1 e2 e3 e4 e5

theorem blist (vec : List ℤ) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 : ℤ)
    (hp : vec = [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11])
    (_h0 : 0 ≤ q0 ∧ q0 ≤ 4 ∧ q0 ≤ 4 * 4 ∧ 4 - q0 ≤ 4 * (6 - 4))
    (_h1 : 0 ≤ q1 ∧ q1 ≤ 1 ∧ q1 ≤ 1 * 5 ∧ 1 - q1 ≤ 1 * (6 - 5))
    (_h2 : 0 ≤ q2 ∧ q2 ≤ 1 ∧ q2 ≤ 1 * 3 ∧ 1 - q2 ≤ 1 * (6 - 3))
    (_h3 : 0 ≤ q3 ∧ q3 ≤ 2 ∧ q3 ≤ 2 * 5 ∧ 2 - q3 ≤ 2 * (6 - 5))
    (_h4 : 0 ≤ q4 ∧ q4 ≤ 4 ∧ q4 ≤ 4 * 3 ∧ 4 - q4 ≤ 4 * (6 - 3))
    (_h5 : 0 ≤ q5 ∧ q5 ≤ 1 ∧ q5 ≤ 1 * 4 ∧ 1 - q5 ≤ 1 * (6 - 4))
    (_h6 : 0 ≤ q6 ∧ q6 ≤ 1 ∧ q6 ≤ 1 * 5 ∧ 1 - q6 ≤ 1 * (6 - 5))
    (_h7 : 0 ≤ q7 ∧ q7 ≤ 1 ∧ q7 ≤ 1 * 2 ∧ 1 - q7 ≤ 1 * (6 - 2))
    (_h8 : 0 ≤ q8 ∧ q8 ≤ 1 ∧ q8 ≤ 1 * 3 ∧ 1 - q8 ≤ 1 * (6 - 3))
    (_h9 : 0 ≤ q9 ∧ q9 ≤ 2 ∧ q9 ≤ 2 * 1 ∧ 2 - q9 ≤ 2 * (6 - 1))
    (_h10 : 0 ≤ q10 ∧ q10 ≤ 1 ∧ q10 ≤ 1 * 2 ∧ 1 - q10 ≤ 1 * (6 - 2))
    (_h11 : 0 ≤ q11 ∧ q11 ≤ 2 ∧ q11 ≤ 2 * 1 ∧ 2 - q11 ≤ 2 * (6 - 1))
    (_e0 : q0 * 1 + (q1 * 1 + (q2 * 1 + (q3 * 1 + (q4 * 1 + (q5 * 1 + (q6 * 1 + (q7 * 1 + (q8 * 1 + (q9 * 1 + (q10 * 1 + (q11 * 1 + 0))))))))))) = 11)
    (_e1 : q0 * 0 + (q1 * 0 + (q2 * 0 + (q3 * 0 + (q4 * 0 + (q5 * 0 + (q6 * 0 + (q7 * 0 + (q8 * 0 + (q9 * 1 + (q10 * 1 + (q11 * 1 + 0))))))))))) = 1)
    (_e2 : q0 * 0 + (q1 * 0 + (q2 * 0 + (q3 * 1 + (q4 * 1 + (q5 * 1 + (q6 * 1 + (q7 * 1 + (q8 * 1 + (q9 * 0 + (q10 * 0 + (q11 * 0 + 0))))))))))) = 6)
    (_e3 : q0 * 1 + (q1 * 2 + (q2 * 2 + (q3 * 0 + (q4 * 0 + (q5 * 1 + (q6 * 1 + (q7 * 1 + (q8 * 1 + (q9 * 0 + (q10 * 0 + (q11 * 1 + 0))))))))))) = 8)
    (_e4 : q0 * 1 + (q1 * 0 + (q2 * 1 + (q3 * 0 + (q4 * 1 + (q5 * 0 + (q6 * 0 + (q7 * 1 + (q8 * 1 + (q9 * 0 + (q10 * 0 + (q11 * 0 + 0))))))))))) = 6)
    (_e5 : q0 * 4 + (q1 * 5 + (q2 * 3 + (q3 * 5 + (q4 * 3 + (q5 * 4 + (q6 * 5 + (q7 * 2 + (q8 * 3 + (q9 * 1 + (q10 * 2 + (q11 * 1 + 0))))))))))) = 41)
    : vec = bQ0 ∨ vec = bQ1 ∨ vec = bQ2 ∨ vec = bQ3 ∨ vec = bQ4 ∨ vec = bQ5 ∨ vec = bQ6 ∨ vec = bQ7 ∨ vec = bQ8 ∨ vec = bQ9 ∨ vec = bQ10 ∨ vec = bQ11 ∨ vec = bQ12 ∨ vec = bQ13 ∨ vec = bQ14 ∨ vec = bQ15 ∨ vec = bQ16 := by
  have finite : ∀ (t2 t5 t6 t7 t8 t10 : Bool),
      let q2 : ℤ := t2.toNat
      let q5 : ℤ := t5.toNat
      let q6 : ℤ := t6.toNat
      let q7 : ℤ := t7.toNat
      let q8 : ℤ := t8.toNat
      let q10 : ℤ := t10.toNat
      let q0 : ℤ := 2 + q5 + q7 - q10
      let q1 : ℤ := 2 - q2 - q5 - q7 + q10
      let q3 : ℤ := 2 + q2 - q6 + q7 - q10
      let q4 : ℤ := 4 - q2 - q5 - 2 * q7 - q8 + q10
      let q9 : ℤ := -1 + q6 + q8
      let q11 : ℤ := 2 - q6 - q8 - q10
      let y : List ℤ := [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11]
      ((0 ≤ q0 ∧ q0 ≤ 4) ∧ (0 ≤ q1 ∧ q1 ≤ 1) ∧ (0 ≤ q3 ∧ q3 ≤ 2) ∧ (0 ≤ q4 ∧ q4 ≤ 4) ∧ (0 ≤ q9 ∧ q9 ≤ 2) ∧ (0 ≤ q11 ∧ q11 ≤ 2)) →
        y = bQ0 ∨ y = bQ1 ∨ y = bQ2 ∨ y = bQ3 ∨ y = bQ4 ∨ y = bQ5 ∨ y = bQ6 ∨ y = bQ7 ∨ y = bQ8 ∨ y = bQ9 ∨ y = bQ10 ∨ y = bQ11 ∨ y = bQ12 ∨ y = bQ13 ∨ y = bQ14 ∨ y = bQ15 ∨ y = bQ16 := by decide +kernel
  have p0 : q0 = 2 + q5 + q7 - q10 := by omega
  have p1 : q1 = 2 - q2 - q5 - q7 + q10 := by omega
  have p3 : q3 = 2 + q2 - q6 + q7 - q10 := by omega
  have p4 : q4 = 4 - q2 - q5 - 2 * q7 - q8 + q10 := by omega
  have p9 : q9 = -1 + q6 + q8 := by omega
  have p11 : q11 = 2 - q6 - q8 - q10 := by omega
  have bounds : (0 ≤ q0 ∧ q0 ≤ 4) ∧ (0 ≤ q1 ∧ q1 ≤ 1) ∧ (0 ≤ q3 ∧ q3 ≤ 2) ∧ (0 ≤ q4 ∧ q4 ≤ 4) ∧ (0 ≤ q9 ∧ q9 ≤ 2) ∧ (0 ≤ q11 ∧ q11 ≤ 2) := ⟨⟨_h0.1,_h0.2.1⟩,⟨_h1.1,_h1.2.1⟩,⟨_h3.1,_h3.2.1⟩,⟨_h4.1,_h4.2.1⟩,⟨_h9.1,_h9.2.1⟩,⟨_h11.1,_h11.2.1⟩⟩
  obtain ⟨t2,r2⟩ : ∃ t : Bool, q2 = (t.toNat : ℤ) := by
    rcases (show q2 = 0 ∨ q2 = 1 by omega) with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  obtain ⟨t5,r5⟩ : ∃ t : Bool, q5 = (t.toNat : ℤ) := by
    rcases (show q5 = 0 ∨ q5 = 1 by omega) with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  obtain ⟨t6,r6⟩ : ∃ t : Bool, q6 = (t.toNat : ℤ) := by
    rcases (show q6 = 0 ∨ q6 = 1 by omega) with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  obtain ⟨t7,r7⟩ : ∃ t : Bool, q7 = (t.toNat : ℤ) := by
    rcases (show q7 = 0 ∨ q7 = 1 by omega) with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  obtain ⟨t8,r8⟩ : ∃ t : Bool, q8 = (t.toNat : ℤ) := by
    rcases (show q8 = 0 ∨ q8 = 1 by omega) with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  obtain ⟨t10,r10⟩ : ∃ t : Bool, q10 = (t.toNat : ℤ) := by
    rcases (show q10 = 0 ∨ q10 = 1 by omega) with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  rw [hp]
  simp only [p0,p1,p3,p4,p9,p11,r2,r5,r6,r7,r8,r10] at bounds ⊢
  exact finite t2 t5 t6 t7 t8 t10 bounds

theorem brow {i : Word} {c : Cells} {G : Finset Word} (h : Group i c G Cell.b 6 10 ⟨1,6,8,6,41⟩)
    (hm : vs.map (freq c) = ms) {x : Word} (hx : x ∈ G) :
    (profileOf c vs i x) = bQ0 ∨ (profileOf c vs i x) = bQ1 ∨ (profileOf c vs i x) = bQ2 ∨ (profileOf c vs i x) = bQ3 ∨ (profileOf c vs i x) = bQ4 ∨ (profileOf c vs i x) = bQ5 ∨ (profileOf c vs i x) = bQ6 ∨ (profileOf c vs i x) = bQ7 ∨ (profileOf c vs i x) = bQ8 ∨ (profileOf c vs i x) = bQ9 ∨ (profileOf c vs i x) = bQ10 ∨ (profileOf c vs i x) = bQ11 ∨ (profileOf c vs i x) = bQ12 ∨ (profileOf c vs i x) = bQ13 ∨ (profileOf c vs i x) = bQ14 ∨ (profileOf c vs i x) = bQ15 ∨ (profileOf c vs i x) = bQ16 := by
  have hc := cover distinct hm (by decide +kernel)
  simp only [vs,ms,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hm
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11⟩ := hm
  have e0 := weight c (agree i x) vs distinct hc (fun _ => 1)
  have g : (∑ z, agree i x z * 1) = 11 := by simp [agrSize,h.anchor x hx]
  rw [g] at e0
  have e1 := weight c (agree i x) vs distinct hc Cell.s
  rw [h.s x hx] at e1
  have e2 := weight c (agree i x) vs distinct hc Cell.v
  rw [h.v x hx] at e2
  have e3 := weight c (agree i x) vs distinct hc Cell.a
  rw [h.a x hx] at e3
  have e4 := weight c (agree i x) vs distinct hc Cell.w
  rw [h.w x hx] at e4
  have e5 := weight c (agree i x) vs distinct hc Cell.b
  rw [h.b x hx] at e5
  simp only [vs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at e0 e1 e2 e3 e4 e5
  have z0 := h.box hx ⟨0,0,1,1,4⟩
  rw [m0] at z0
  have z1 := h.box hx ⟨0,0,2,0,5⟩
  rw [m1] at z1
  have z2 := h.box hx ⟨0,0,2,1,3⟩
  rw [m2] at z2
  have z3 := h.box hx ⟨0,1,0,0,5⟩
  rw [m3] at z3
  have z4 := h.box hx ⟨0,1,0,1,3⟩
  rw [m4] at z4
  have z5 := h.box hx ⟨0,1,1,0,4⟩
  rw [m5] at z5
  have z6 := h.box hx ⟨0,1,1,0,5⟩
  rw [m6] at z6
  have z7 := h.box hx ⟨0,1,1,1,2⟩
  rw [m7] at z7
  have z8 := h.box hx ⟨0,1,1,1,3⟩
  rw [m8] at z8
  have z9 := h.box hx ⟨1,0,0,0,1⟩
  rw [m9] at z9
  have z10 := h.box hx ⟨1,0,0,0,2⟩
  rw [m10] at z10
  have z11 := h.box hx ⟨1,0,1,0,1⟩
  rw [m11] at z11
  exact blist (profileOf c vs i x) (part c (agree i x) ⟨0,0,1,1,4⟩) (part c (agree i x) ⟨0,0,2,0,5⟩) (part c (agree i x) ⟨0,0,2,1,3⟩) (part c (agree i x) ⟨0,1,0,0,5⟩) (part c (agree i x) ⟨0,1,0,1,3⟩) (part c (agree i x) ⟨0,1,1,0,4⟩) (part c (agree i x) ⟨0,1,1,0,5⟩) (part c (agree i x) ⟨0,1,1,1,2⟩) (part c (agree i x) ⟨0,1,1,1,3⟩) (part c (agree i x) ⟨1,0,0,0,1⟩) (part c (agree i x) ⟨1,0,0,0,2⟩) (part c (agree i x) ⟨1,0,1,0,1⟩) rfl z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 e0 e1 e2 e3 e4 e5
end A21L45.Energy.C20
