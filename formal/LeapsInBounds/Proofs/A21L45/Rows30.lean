import LeapsInBounds.Proofs.A21L45.Cut30
import LeapsInBounds.Proofs.A21L45.Groups

namespace A21L45.Energy.C30
open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 6500000

theorem klist (vec : List ℤ) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 : ℤ)
    (hp : vec = [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9])
    (_h0 : 0 ≤ q0 ∧ q0 ≤ 1 ∧ q0 ≤ 1 * 0 ∧ 1 - q0 ≤ 1 * (2 - 0))
    (_h1 : 0 ≤ q1 ∧ q1 ≤ 5 ∧ q1 ≤ 5 * 0 ∧ 5 - q1 ≤ 5 * (2 - 0))
    (_h2 : 0 ≤ q2 ∧ q2 ≤ 1 ∧ q2 ≤ 1 * 1 ∧ 1 - q2 ≤ 1 * (2 - 1))
    (_h3 : 0 ≤ q3 ∧ q3 ≤ 3 ∧ q3 ≤ 3 * 1 ∧ 3 - q3 ≤ 3 * (2 - 1))
    (_h4 : 0 ≤ q4 ∧ q4 ≤ 1 ∧ q4 ≤ 1 * 1 ∧ 1 - q4 ≤ 1 * (2 - 1))
    (_h5 : 0 ≤ q5 ∧ q5 ≤ 3 ∧ q5 ≤ 3 * 1 ∧ 3 - q5 ≤ 3 * (2 - 1))
    (_h6 : 0 ≤ q6 ∧ q6 ≤ 2 ∧ q6 ≤ 2 * 1 ∧ 2 - q6 ≤ 2 * (2 - 1))
    (_h7 : 0 ≤ q7 ∧ q7 ≤ 2 ∧ q7 ≤ 2 * 0 ∧ 2 - q7 ≤ 2 * (2 - 0))
    (_h8 : 0 ≤ q8 ∧ q8 ≤ 2 ∧ q8 ≤ 2 * 0 ∧ 2 - q8 ≤ 2 * (2 - 0))
    (_h9 : 0 ≤ q9 ∧ q9 ≤ 1 ∧ q9 ≤ 1 * 0 ∧ 1 - q9 ≤ 1 * (2 - 0))
    (_e0 : q0 * 1 + (q1 * 1 + (q2 * 1 + (q3 * 1 + (q4 * 1 + (q5 * 1 + (q6 * 1 + (q7 * 1 + (q8 * 1 + (q9 * 1 + 0))))))))) = 5)
    (_e1 : q0 * 0 + (q1 * 0 + (q2 * 0 + (q3 * 0 + (q4 * 0 + (q5 * 0 + (q6 * 0 + (q7 * 1 + (q8 * 1 + (q9 * 1 + 0))))))))) = 0)
    (_e2 : q0 * 0 + (q1 * 0 + (q2 * 1 + (q3 * 1 + (q4 * 1 + (q5 * 1 + (q6 * 1 + (q7 * 0 + (q8 * 0 + (q9 * 0 + 0))))))))) = 5)
    (_e3 : q0 * 2 + (q1 * 2 + (q2 * 0 + (q3 * 0 + (q4 * 1 + (q5 * 1 + (q6 * 1 + (q7 * 0 + (q8 * 1 + (q9 * 1 + 0))))))))) = 3)
    (_e4 : q0 * 0 + (q1 * 1 + (q2 * 1 + (q3 * 1 + (q4 * 0 + (q5 * 0 + (q6 * 1 + (q7 * 0 + (q8 * 0 + (q9 * 0 + 0))))))))) = 3)
    (_e5 : q0 * 5 + (q1 * 3 + (q2 * 2 + (q3 * 3 + (q4 * 3 + (q5 * 4 + (q6 * 2 + (q7 * 2 + (q8 * 0 + (q9 * 1 + 0))))))))) = 15)
    : vec = kQ0 ∨ vec = kQ1 := by
  have finite : ∀ (t4 : Bool),
      let q4 : ℤ := t4.toNat
      let q0 : ℤ := 0
      let q1 : ℤ := 0
      let q2 : ℤ := 1 - q4
      let q3 : ℤ := 1 + q4
      let q5 : ℤ := 2 - q4
      let q6 : ℤ := 1
      let q7 : ℤ := 0
      let q8 : ℤ := 0
      let q9 : ℤ := 0
      let y : List ℤ := [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9]
      ((0 ≤ q0 ∧ q0 ≤ 1) ∧ (0 ≤ q1 ∧ q1 ≤ 5) ∧ (0 ≤ q2 ∧ q2 ≤ 1) ∧ (0 ≤ q3 ∧ q3 ≤ 3) ∧ (0 ≤ q5 ∧ q5 ≤ 3) ∧ (0 ≤ q6 ∧ q6 ≤ 2) ∧ (0 ≤ q7 ∧ q7 ≤ 2) ∧ (0 ≤ q8 ∧ q8 ≤ 2) ∧ (0 ≤ q9 ∧ q9 ≤ 1)) →
        y = kQ0 ∨ y = kQ1 := by decide +kernel
  have p0 : q0 = 0 := by omega
  have p1 : q1 = 0 := by omega
  have p2 : q2 = 1 - q4 := by omega
  have p3 : q3 = 1 + q4 := by omega
  have p5 : q5 = 2 - q4 := by omega
  have p6 : q6 = 1 := by omega
  have p7 : q7 = 0 := by omega
  have p8 : q8 = 0 := by omega
  have p9 : q9 = 0 := by omega
  have bounds : (0 ≤ q0 ∧ q0 ≤ 1) ∧ (0 ≤ q1 ∧ q1 ≤ 5) ∧ (0 ≤ q2 ∧ q2 ≤ 1) ∧ (0 ≤ q3 ∧ q3 ≤ 3) ∧ (0 ≤ q5 ∧ q5 ≤ 3) ∧ (0 ≤ q6 ∧ q6 ≤ 2) ∧ (0 ≤ q7 ∧ q7 ≤ 2) ∧ (0 ≤ q8 ∧ q8 ≤ 2) ∧ (0 ≤ q9 ∧ q9 ≤ 1) := ⟨⟨_h0.1,_h0.2.1⟩,⟨_h1.1,_h1.2.1⟩,⟨_h2.1,_h2.2.1⟩,⟨_h3.1,_h3.2.1⟩,⟨_h5.1,_h5.2.1⟩,⟨_h6.1,_h6.2.1⟩,⟨_h7.1,_h7.2.1⟩,⟨_h8.1,_h8.2.1⟩,⟨_h9.1,_h9.2.1⟩⟩
  obtain ⟨t4,r4⟩ : ∃ t : Bool, q4 = (t.toNat : ℤ) := by
    rcases (show q4 = 0 ∨ q4 = 1 by omega) with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  rw [hp]
  simp only [p0,p1,p2,p3,p5,p6,p7,p8,p9,r4] at bounds ⊢
  exact finite t4 bounds

theorem krow {i : Word} {c : Cells} {G : Finset Word} (h : Group i c G Cell.v 2 16 ⟨0,5,3,3,15⟩)
    (hm : vs.map (freq c) = ms) {x : Word} (hx : x ∈ G) :
    (profileOf c vs i x) = kQ0 ∨ (profileOf c vs i x) = kQ1 := by
  have hc := cover distinct hm (by decide +kernel)
  simp only [vs,ms,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hm
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,m9⟩ := hm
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
  have z0 := h.box hx ⟨0,0,2,0,5⟩
  rw [m0] at z0
  have z1 := h.box hx ⟨0,0,2,1,3⟩
  rw [m1] at z1
  have z2 := h.box hx ⟨0,1,0,1,2⟩
  rw [m2] at z2
  have z3 := h.box hx ⟨0,1,0,1,3⟩
  rw [m3] at z3
  have z4 := h.box hx ⟨0,1,1,0,3⟩
  rw [m4] at z4
  have z5 := h.box hx ⟨0,1,1,0,4⟩
  rw [m5] at z5
  have z6 := h.box hx ⟨0,1,1,1,2⟩
  rw [m6] at z6
  have z7 := h.box hx ⟨1,0,0,0,2⟩
  rw [m7] at z7
  have z8 := h.box hx ⟨1,0,1,0,0⟩
  rw [m8] at z8
  have z9 := h.box hx ⟨1,0,1,0,1⟩
  rw [m9] at z9
  exact klist (profileOf c vs i x) (part c (agree i x) ⟨0,0,2,0,5⟩) (part c (agree i x) ⟨0,0,2,1,3⟩) (part c (agree i x) ⟨0,1,0,1,2⟩) (part c (agree i x) ⟨0,1,0,1,3⟩) (part c (agree i x) ⟨0,1,1,0,3⟩) (part c (agree i x) ⟨0,1,1,0,4⟩) (part c (agree i x) ⟨0,1,1,1,2⟩) (part c (agree i x) ⟨1,0,0,0,2⟩) (part c (agree i x) ⟨1,0,1,0,0⟩) (part c (agree i x) ⟨1,0,1,0,1⟩) rfl z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 e0 e1 e2 e3 e4 e5

theorem alist (vec : List ℤ) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 : ℤ)
    (hp : vec = [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9])
    (_h0 : 0 ≤ q0 ∧ q0 ≤ 1 ∧ q0 ≤ 1 * 2 ∧ 1 - q0 ≤ 1 * (3 - 2))
    (_h1 : 0 ≤ q1 ∧ q1 ≤ 5 ∧ q1 ≤ 5 * 2 ∧ 5 - q1 ≤ 5 * (3 - 2))
    (_h2 : 0 ≤ q2 ∧ q2 ≤ 1 ∧ q2 ≤ 1 * 0 ∧ 1 - q2 ≤ 1 * (3 - 0))
    (_h3 : 0 ≤ q3 ∧ q3 ≤ 3 ∧ q3 ≤ 3 * 0 ∧ 3 - q3 ≤ 3 * (3 - 0))
    (_h4 : 0 ≤ q4 ∧ q4 ≤ 1 ∧ q4 ≤ 1 * 1 ∧ 1 - q4 ≤ 1 * (3 - 1))
    (_h5 : 0 ≤ q5 ∧ q5 ≤ 3 ∧ q5 ≤ 3 * 1 ∧ 3 - q5 ≤ 3 * (3 - 1))
    (_h6 : 0 ≤ q6 ∧ q6 ≤ 2 ∧ q6 ≤ 2 * 1 ∧ 2 - q6 ≤ 2 * (3 - 1))
    (_h7 : 0 ≤ q7 ∧ q7 ≤ 2 ∧ q7 ≤ 2 * 0 ∧ 2 - q7 ≤ 2 * (3 - 0))
    (_h8 : 0 ≤ q8 ∧ q8 ≤ 2 ∧ q8 ≤ 2 * 1 ∧ 2 - q8 ≤ 2 * (3 - 1))
    (_h9 : 0 ≤ q9 ∧ q9 ≤ 1 ∧ q9 ≤ 1 * 1 ∧ 1 - q9 ≤ 1 * (3 - 1))
    (_e0 : q0 * 1 + (q1 * 1 + (q2 * 1 + (q3 * 1 + (q4 * 1 + (q5 * 1 + (q6 * 1 + (q7 * 1 + (q8 * 1 + (q9 * 1 + 0))))))))) = 7)
    (_e1 : q0 * 0 + (q1 * 0 + (q2 * 0 + (q3 * 0 + (q4 * 0 + (q5 * 0 + (q6 * 0 + (q7 * 1 + (q8 * 1 + (q9 * 1 + 0))))))))) = 1)
    (_e2 : q0 * 0 + (q1 * 0 + (q2 * 1 + (q3 * 1 + (q4 * 1 + (q5 * 1 + (q6 * 1 + (q7 * 0 + (q8 * 0 + (q9 * 0 + 0))))))))) = 2)
    (_e3 : q0 * 2 + (q1 * 2 + (q2 * 0 + (q3 * 0 + (q4 * 1 + (q5 * 1 + (q6 * 1 + (q7 * 0 + (q8 * 1 + (q9 * 1 + 0))))))))) = 11)
    (_e4 : q0 * 0 + (q1 * 1 + (q2 * 1 + (q3 * 1 + (q4 * 0 + (q5 * 0 + (q6 * 1 + (q7 * 0 + (q8 * 0 + (q9 * 0 + 0))))))))) = 4)
    (_e5 : q0 * 5 + (q1 * 3 + (q2 * 2 + (q3 * 3 + (q4 * 3 + (q5 * 4 + (q6 * 2 + (q7 * 2 + (q8 * 0 + (q9 * 1 + 0))))))))) = 20)
    : vec = aQ0 ∨ vec = aQ1 ∨ vec = aQ2 ∨ vec = aQ3 := by
  have finite : ∀ (t0 t9 : Bool),
      let q0 : ℤ := t0.toNat
      let q9 : ℤ := t9.toNat
      let q1 : ℤ := 4 - q0
      let q2 : ℤ := 0
      let q3 : ℤ := 0
      let q4 : ℤ := 0 + q9
      let q5 : ℤ := 2 - q0 - q9
      let q6 : ℤ := 0 + q0
      let q7 : ℤ := 0
      let q8 : ℤ := 1 - q9
      let y : List ℤ := [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9]
      ((0 ≤ q1 ∧ q1 ≤ 5) ∧ (0 ≤ q2 ∧ q2 ≤ 1) ∧ (0 ≤ q3 ∧ q3 ≤ 3) ∧ (0 ≤ q4 ∧ q4 ≤ 1) ∧ (0 ≤ q5 ∧ q5 ≤ 3) ∧ (0 ≤ q6 ∧ q6 ≤ 2) ∧ (0 ≤ q7 ∧ q7 ≤ 2) ∧ (0 ≤ q8 ∧ q8 ≤ 2)) →
        y = aQ0 ∨ y = aQ1 ∨ y = aQ2 ∨ y = aQ3 := by decide +kernel
  have p1 : q1 = 4 - q0 := by omega
  have p2 : q2 = 0 := by omega
  have p3 : q3 = 0 := by omega
  have p4 : q4 = 0 + q9 := by omega
  have p5 : q5 = 2 - q0 - q9 := by omega
  have p6 : q6 = 0 + q0 := by omega
  have p7 : q7 = 0 := by omega
  have p8 : q8 = 1 - q9 := by omega
  have bounds : (0 ≤ q1 ∧ q1 ≤ 5) ∧ (0 ≤ q2 ∧ q2 ≤ 1) ∧ (0 ≤ q3 ∧ q3 ≤ 3) ∧ (0 ≤ q4 ∧ q4 ≤ 1) ∧ (0 ≤ q5 ∧ q5 ≤ 3) ∧ (0 ≤ q6 ∧ q6 ≤ 2) ∧ (0 ≤ q7 ∧ q7 ≤ 2) ∧ (0 ≤ q8 ∧ q8 ≤ 2) := ⟨⟨_h1.1,_h1.2.1⟩,⟨_h2.1,_h2.2.1⟩,⟨_h3.1,_h3.2.1⟩,⟨_h4.1,_h4.2.1⟩,⟨_h5.1,_h5.2.1⟩,⟨_h6.1,_h6.2.1⟩,⟨_h7.1,_h7.2.1⟩,⟨_h8.1,_h8.2.1⟩⟩
  obtain ⟨t0,r0⟩ : ∃ t : Bool, q0 = (t.toNat : ℤ) := by
    rcases (show q0 = 0 ∨ q0 = 1 by omega) with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  obtain ⟨t9,r9⟩ : ∃ t : Bool, q9 = (t.toNat : ℤ) := by
    rcases (show q9 = 0 ∨ q9 = 1 by omega) with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  rw [hp]
  simp only [p1,p2,p3,p4,p5,p6,p7,p8,r0,r9] at bounds ⊢
  exact finite t0 t9 bounds

theorem arow {i : Word} {c : Cells} {G : Finset Word} (h : Group i c G Cell.a 3 14 ⟨1,2,11,4,20⟩)
    (hm : vs.map (freq c) = ms) {x : Word} (hx : x ∈ G) :
    (profileOf c vs i x) = aQ0 ∨ (profileOf c vs i x) = aQ1 ∨ (profileOf c vs i x) = aQ2 ∨ (profileOf c vs i x) = aQ3 := by
  have hc := cover distinct hm (by decide +kernel)
  simp only [vs,ms,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hm
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,m9⟩ := hm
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
  have z0 := h.box hx ⟨0,0,2,0,5⟩
  rw [m0] at z0
  have z1 := h.box hx ⟨0,0,2,1,3⟩
  rw [m1] at z1
  have z2 := h.box hx ⟨0,1,0,1,2⟩
  rw [m2] at z2
  have z3 := h.box hx ⟨0,1,0,1,3⟩
  rw [m3] at z3
  have z4 := h.box hx ⟨0,1,1,0,3⟩
  rw [m4] at z4
  have z5 := h.box hx ⟨0,1,1,0,4⟩
  rw [m5] at z5
  have z6 := h.box hx ⟨0,1,1,1,2⟩
  rw [m6] at z6
  have z7 := h.box hx ⟨1,0,0,0,2⟩
  rw [m7] at z7
  have z8 := h.box hx ⟨1,0,1,0,0⟩
  rw [m8] at z8
  have z9 := h.box hx ⟨1,0,1,0,1⟩
  rw [m9] at z9
  exact alist (profileOf c vs i x) (part c (agree i x) ⟨0,0,2,0,5⟩) (part c (agree i x) ⟨0,0,2,1,3⟩) (part c (agree i x) ⟨0,1,0,1,2⟩) (part c (agree i x) ⟨0,1,0,1,3⟩) (part c (agree i x) ⟨0,1,1,0,3⟩) (part c (agree i x) ⟨0,1,1,0,4⟩) (part c (agree i x) ⟨0,1,1,1,2⟩) (part c (agree i x) ⟨1,0,0,0,2⟩) (part c (agree i x) ⟨1,0,1,0,0⟩) (part c (agree i x) ⟨1,0,1,0,1⟩) rfl z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 e0 e1 e2 e3 e4 e5

theorem blist (vec : List ℤ) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 : ℤ)
    (hp : vec = [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9])
    (_h0 : 0 ≤ q0 ∧ q0 ≤ 1 ∧ q0 ≤ 1 * 5 ∧ 1 - q0 ≤ 1 * (5 - 5))
    (_h1 : 0 ≤ q1 ∧ q1 ≤ 5 ∧ q1 ≤ 5 * 3 ∧ 5 - q1 ≤ 5 * (5 - 3))
    (_h2 : 0 ≤ q2 ∧ q2 ≤ 1 ∧ q2 ≤ 1 * 2 ∧ 1 - q2 ≤ 1 * (5 - 2))
    (_h3 : 0 ≤ q3 ∧ q3 ≤ 3 ∧ q3 ≤ 3 * 3 ∧ 3 - q3 ≤ 3 * (5 - 3))
    (_h4 : 0 ≤ q4 ∧ q4 ≤ 1 ∧ q4 ≤ 1 * 3 ∧ 1 - q4 ≤ 1 * (5 - 3))
    (_h5 : 0 ≤ q5 ∧ q5 ≤ 3 ∧ q5 ≤ 3 * 4 ∧ 3 - q5 ≤ 3 * (5 - 4))
    (_h6 : 0 ≤ q6 ∧ q6 ≤ 2 ∧ q6 ≤ 2 * 2 ∧ 2 - q6 ≤ 2 * (5 - 2))
    (_h7 : 0 ≤ q7 ∧ q7 ≤ 2 ∧ q7 ≤ 2 * 2 ∧ 2 - q7 ≤ 2 * (5 - 2))
    (_h8 : 0 ≤ q8 ∧ q8 ≤ 2 ∧ q8 ≤ 2 * 0 ∧ 2 - q8 ≤ 2 * (5 - 0))
    (_h9 : 0 ≤ q9 ∧ q9 ≤ 1 ∧ q9 ≤ 1 * 1 ∧ 1 - q9 ≤ 1 * (5 - 1))
    (_e0 : q0 * 1 + (q1 * 1 + (q2 * 1 + (q3 * 1 + (q4 * 1 + (q5 * 1 + (q6 * 1 + (q7 * 1 + (q8 * 1 + (q9 * 1 + 0))))))))) = 11)
    (_e1 : q0 * 0 + (q1 * 0 + (q2 * 0 + (q3 * 0 + (q4 * 0 + (q5 * 0 + (q6 * 0 + (q7 * 1 + (q8 * 1 + (q9 * 1 + 0))))))))) = 1)
    (_e2 : q0 * 0 + (q1 * 0 + (q2 * 1 + (q3 * 1 + (q4 * 1 + (q5 * 1 + (q6 * 1 + (q7 * 0 + (q8 * 0 + (q9 * 0 + 0))))))))) = 6)
    (_e3 : q0 * 2 + (q1 * 2 + (q2 * 0 + (q3 * 0 + (q4 * 1 + (q5 * 1 + (q6 * 1 + (q7 * 0 + (q8 * 1 + (q9 * 1 + 0))))))))) = 12)
    (_e4 : q0 * 0 + (q1 * 1 + (q2 * 1 + (q3 * 1 + (q4 * 0 + (q5 * 0 + (q6 * 1 + (q7 * 0 + (q8 * 0 + (q9 * 0 + 0))))))))) = 6)
    (_e5 : q0 * 5 + (q1 * 3 + (q2 * 2 + (q3 * 3 + (q4 * 3 + (q5 * 4 + (q6 * 2 + (q7 * 2 + (q8 * 0 + (q9 * 1 + 0))))))))) = 35)
    : vec = bQ0 ∨ vec = bQ1 ∨ vec = bQ2 ∨ vec = bQ3 := by
  have finite : ∀ (t4 t9 : Bool),
      let q4 : ℤ := t4.toNat
      let q9 : ℤ := t9.toNat
      let q0 : ℤ := 1
      let q1 : ℤ := 3
      let q2 : ℤ := 1 - q4
      let q3 : ℤ := 1 + q4 + q9
      let q5 : ℤ := 3 - q4
      let q6 : ℤ := 1 - q9
      let q7 : ℤ := 1 - q9
      let q8 : ℤ := 0
      let y : List ℤ := [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9]
      ((0 ≤ q0 ∧ q0 ≤ 1) ∧ (0 ≤ q1 ∧ q1 ≤ 5) ∧ (0 ≤ q2 ∧ q2 ≤ 1) ∧ (0 ≤ q3 ∧ q3 ≤ 3) ∧ (0 ≤ q5 ∧ q5 ≤ 3) ∧ (0 ≤ q6 ∧ q6 ≤ 2) ∧ (0 ≤ q7 ∧ q7 ≤ 2) ∧ (0 ≤ q8 ∧ q8 ≤ 2)) →
        y = bQ0 ∨ y = bQ1 ∨ y = bQ2 ∨ y = bQ3 := by decide +kernel
  have p0 : q0 = 1 := by omega
  have p1 : q1 = 3 := by omega
  have p2 : q2 = 1 - q4 := by omega
  have p3 : q3 = 1 + q4 + q9 := by omega
  have p5 : q5 = 3 - q4 := by omega
  have p6 : q6 = 1 - q9 := by omega
  have p7 : q7 = 1 - q9 := by omega
  have p8 : q8 = 0 := by omega
  have bounds : (0 ≤ q0 ∧ q0 ≤ 1) ∧ (0 ≤ q1 ∧ q1 ≤ 5) ∧ (0 ≤ q2 ∧ q2 ≤ 1) ∧ (0 ≤ q3 ∧ q3 ≤ 3) ∧ (0 ≤ q5 ∧ q5 ≤ 3) ∧ (0 ≤ q6 ∧ q6 ≤ 2) ∧ (0 ≤ q7 ∧ q7 ≤ 2) ∧ (0 ≤ q8 ∧ q8 ≤ 2) := ⟨⟨_h0.1,_h0.2.1⟩,⟨_h1.1,_h1.2.1⟩,⟨_h2.1,_h2.2.1⟩,⟨_h3.1,_h3.2.1⟩,⟨_h5.1,_h5.2.1⟩,⟨_h6.1,_h6.2.1⟩,⟨_h7.1,_h7.2.1⟩,⟨_h8.1,_h8.2.1⟩⟩
  obtain ⟨t4,r4⟩ : ∃ t : Bool, q4 = (t.toNat : ℤ) := by
    rcases (show q4 = 0 ∨ q4 = 1 by omega) with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  obtain ⟨t9,r9⟩ : ∃ t : Bool, q9 = (t.toNat : ℤ) := by
    rcases (show q9 = 0 ∨ q9 = 1 by omega) with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  rw [hp]
  simp only [p0,p1,p2,p3,p5,p6,p7,p8,r4,r9] at bounds ⊢
  exact finite t4 t9 bounds

theorem brow {i : Word} {c : Cells} {G : Finset Word} (h : Group i c G Cell.b 5 10 ⟨1,6,12,6,35⟩)
    (hm : vs.map (freq c) = ms) {x : Word} (hx : x ∈ G) :
    (profileOf c vs i x) = bQ0 ∨ (profileOf c vs i x) = bQ1 ∨ (profileOf c vs i x) = bQ2 ∨ (profileOf c vs i x) = bQ3 := by
  have hc := cover distinct hm (by decide +kernel)
  simp only [vs,ms,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hm
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,m9⟩ := hm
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
  have z0 := h.box hx ⟨0,0,2,0,5⟩
  rw [m0] at z0
  have z1 := h.box hx ⟨0,0,2,1,3⟩
  rw [m1] at z1
  have z2 := h.box hx ⟨0,1,0,1,2⟩
  rw [m2] at z2
  have z3 := h.box hx ⟨0,1,0,1,3⟩
  rw [m3] at z3
  have z4 := h.box hx ⟨0,1,1,0,3⟩
  rw [m4] at z4
  have z5 := h.box hx ⟨0,1,1,0,4⟩
  rw [m5] at z5
  have z6 := h.box hx ⟨0,1,1,1,2⟩
  rw [m6] at z6
  have z7 := h.box hx ⟨1,0,0,0,2⟩
  rw [m7] at z7
  have z8 := h.box hx ⟨1,0,1,0,0⟩
  rw [m8] at z8
  have z9 := h.box hx ⟨1,0,1,0,1⟩
  rw [m9] at z9
  exact blist (profileOf c vs i x) (part c (agree i x) ⟨0,0,2,0,5⟩) (part c (agree i x) ⟨0,0,2,1,3⟩) (part c (agree i x) ⟨0,1,0,1,2⟩) (part c (agree i x) ⟨0,1,0,1,3⟩) (part c (agree i x) ⟨0,1,1,0,3⟩) (part c (agree i x) ⟨0,1,1,0,4⟩) (part c (agree i x) ⟨0,1,1,1,2⟩) (part c (agree i x) ⟨1,0,0,0,2⟩) (part c (agree i x) ⟨1,0,1,0,0⟩) (part c (agree i x) ⟨1,0,1,0,1⟩) rfl z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 e0 e1 e2 e3 e4 e5
end A21L45.Energy.C30
