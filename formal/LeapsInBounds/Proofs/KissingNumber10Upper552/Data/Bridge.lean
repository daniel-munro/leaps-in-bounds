import LeapsInBounds.Proofs.KissingNumber10Upper552.Data.CheckQ

/-! The bridge: the real three-point kernel of the 10D certificate equals the integer polynomials
(`tri_bridge`, `pair_bridge`, `strict10` and the sign facts, as in INTERFACES.md). -/

namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Data

set_option maxRecDepth 100000

open LeapsInBounds.Proofs.KissingNumber10Upper552.BV3 LeapsInBounds.Proofs.KissingNumber10Upper552.Cover

noncomputable def a10 (l : ℕ) : ℝ := ((a10q.getD l 0 : ℚ) : ℝ)
noncomputable def D10 (k : ℕ) (c : Fin 22) : ℝ := (dN k c.val : ℝ) / (yd k : ℝ)
noncomputable def g10 (k : ℕ) (c : Fin 22) (u : ℝ) : ℝ := E1 (gI k c.val) u
noncomputable def b00 : ℝ := (b00q : ℝ)
noncomputable def b01 : ℝ := (b01q : ℝ)
noncomputable def b11 : ℝ := (b11q : ℝ)

theorem eval1_eq (l : IPoly1) (x : ℝ) : eval1 l x = E1 l x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold eval1 at ih ⊢
    simp only [E1, evL_cons] at ih ⊢
    rw [← ih]
    simp

theorem eval2_eq (l : IPoly2) (y z : ℝ) : eval2 l y z = E2 l y z := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    unfold eval2 at ih ⊢
    simp only [List.foldr_cons, E2, evL_cons] at ih ⊢
    rw [ih, eval1_eq]

theorem eval3_eq (l : IPoly3) (x y z : ℝ) : eval3 l x y z = E3 l x y z := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    unfold eval3 at ih ⊢
    simp only [List.foldr_cons, E3, evL_cons] at ih ⊢
    rw [ih, eval2_eq]

theorem all_range {f : ℕ → Bool} {n : ℕ} (h : (List.range n).all f = true) (k : ℕ) (hk : k < n) :
    f k = true :=
  List.all_eq_true.mp h k (List.mem_range.mpr hk)

theorem alpha_k (k : ℕ) (hk : k < 22) : alF k * yd k * zc k = fd :=
  Nat.eq_of_beq_eq_true (all_range alpha_check k hk)

theorem yd_pos (k : ℕ) : (0 : ℝ) < yd k := by unfold yd; simp only [Nat.pow_eq]; positivity

theorem P2_ofI (Y : List (List Int)) (u v : ℝ) : P2 (mapL (mapL ofI) Y) u v = E2 Y u v := by
  unfold P2 E2
  rw [evL_mapL (h := fun r => E1 r v) _ 1 (fun r => by rw [P1_ofI]; ring) u Y]; ring

/-- the Gram block `k` in `LDLᵀ` form -/
theorem Y_eq (k : ℕ) (u v : ℝ) :
    ∑ c : Fin 22, D10 k c * g10 k c u * g10 k c v = P2 (Yk k) u v / (yd k : ℝ) := by
  unfold Yk
  rw [(phom2 u v).rsum, Finset.sum_div]
  show ∑ c : Fin 22, (dN k c.val : ℝ) / (yd k : ℝ) * E1 (gI k c.val) u * E1 (gI k c.val) v = _
  rw [Fin.sum_univ_eq_sum_range (fun c => (dN k c : ℝ) / (yd k : ℝ) * E1 (gI k c) u * E1 (gI k c) v) 22]
  apply Finset.sum_congr rfl
  intro c _
  simp only [P2_outerP, P1_ofI]; ring

theorem raw_swap (D : ℕ → Fin 22 → ℝ) (g : ℕ → Fin 22 → ℝ → ℝ) (u v t : ℝ) :
    threePointRaw 10 21 22 D g v u t = threePointRaw 10 21 22 D g u v t := by
  unfold threePointRaw
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro c _
  rw [threePointZonal_10, threePointZonal_10, mul_comm v u, mul_comm (1 - v ^ 2)]
  ring

theorem sym_eq (D : ℕ → Fin 22 → ℝ) (g : ℕ → Fin 22 → ℝ → ℝ) (u v t : ℝ) :
    threePointSym 10 21 22 D g u v t =
      (threePointRaw 10 21 22 D g u v t + threePointRaw 10 21 22 D g u t v +
        threePointRaw 10 21 22 D g v t u) / 3 := by
  unfold threePointSym
  rw [raw_swap D g u v t, raw_swap D g u t v, raw_swap D g v t u]
  ring

theorem raw10 (u v t : ℝ) :
    (fd : ℝ) * threePointRaw 10 21 22 D10 g10 u v t = P3 CPF u v t := by
  rw [(phom3 u v t).eq_of_isZero _ _ cA, P3_Fh]
  unfold threePointRaw
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < 22 := Finset.mem_range.mp hk
  rw [← Finset.sum_mul, Y_eq, ← (phom2 u v).eq_of_isZero _ _ (all_range cY k hk')]
  have hy := (yd_pos k).ne'
  have h1' : (fd : ℝ) = (alF k : ℝ) * (yd k : ℝ) * (zc k : ℝ) := by exact_mod_cast (alpha_k k hk').symm
  rw [h1']
  field_simp

theorem G_shift (x y z : ℝ) : P3 CPFxyz x y z = P3 CPF (2 * x - 1) (2 * y - 1) (2 * z - 1) := by
  rw [(phom3 x y z).eq_of_isZero _ _ cD, P3_shZ, (phom3 x y _).eq_of_isZero _ _ cC, P3_shY,
    (phom3 x _ _).eq_of_isZero _ _ cB, P3_shX]

theorem P3_PsL (p : List (List (List NP))) (x y z : ℝ) :
    P3 (PsL p) x y z = P3 p x y z + P3 p x z y + P3 p y z x := by
  unfold PsL
  rw [show addL pp2 = pp3.add from rfl, (phom3 x y z).add, (phom3 x y z).add, P3_sw23, P3_sw12, P3_sw23]

theorem toI_eq (a : NP) : ((Int.subNatNat a.1 a.2 : Int) : ℝ) = hP a := by simp [hP, Int.subNatNat_eq_coe]

theorem P1_toI (r : List NP) (z : ℝ) : E1 (mapL (fun a : NP => Int.subNatNat a.1 a.2) r) z = P1 r z := by
  unfold E1 P1; rw [evL_mapL (h := hP) _ 1 (fun a => by rw [toI_eq]; ring)]; ring

theorem P2_toI (s : List (List NP)) (y z : ℝ) :
    E2 (mapL (mapL (fun a : NP => Int.subNatNat a.1 a.2)) s) y z = P2 s y z := by
  unfold E2 P2; rw [evL_mapL (h := fun r => P1 r z) _ 1 (fun r => by rw [P1_toI]; ring)]; ring

theorem E3_Q10 (x y z : ℝ) :
    E3 Q10 x y z = 2 ^ bB * (P3 CPFxyz x y z + P3 CPFxyz x z y + P3 CPFxyz y z x) + 3 * fd * bN := by
  have hq : E3 Q10 x y z = P3 Qp x y z := by
    unfold Q10 E3 P3
    rw [evL_mapL (h := fun s => P2 s y z) _ 1 (fun s => by rw [P2_toI]; ring)]; ring
  rw [hq]
  unfold Qp
  rw [show addL pp2 = pp3.add from rfl, (phom3 x y z).add, show smulL pp2 = pp3.smul from rfl,
    (phom3 x y z).smul, P3_PsL]
  simp [P3, P2, P1, hP, Nat.pow_eq]

theorem tri_bridge : ∀ u v t : ℝ,
    b11 + threePointSym 10 21 22 D10 g10 u v t =
      eval3 Q10 ((u + 1) / 2) ((v + 1) / 2) ((t + 1) / 2) / den10 := by
  intro u v t
  have e : ∀ w : ℝ, 2 * ((w + 1) / 2) - 1 = w := fun w => by ring
  rw [eval3_eq, E3_Q10, G_shift, G_shift, G_shift]
  simp only [e]
  rw [← raw10, ← raw10, ← raw10, sym_eq]
  have hfd : (0 : ℝ) < fd := by exact_mod_cast den_pos.2.2
  unfold b11 b11q dy den10
  simp only [Nat.pow_eq]
  push_cast
  field_simp
  ring

theorem E3_diag (x : ℝ) : E3 Q10 x x 1 = E1 dgQ x := by
  have h1 : E1 dgQ x = evL (evL (fun c : Int => (c : ℝ)) x) x (mapL (mapL sumI) Q10) :=
    evL_diag2 isHom_int x _
  have h2 : ∀ s : List (List Int), evL (fun c : Int => (c : ℝ)) x (mapL sumI s) = E2 s x 1 := by
    intro s
    rw [evL_mapL (h := fun r => E1 r 1) _ 1 (fun r => by simp [E1_one]) x s]
    unfold E2; ring
  rw [h1, evL_mapL (h := fun s => E2 s x 1) _ 1 (fun s => by simp [h2]) x Q10]
  unfold E3; ring

theorem F1_mapInt (q : ℚ) (l : List Int) (x : ℝ) :
    F1 (mapL (fun n : Int => (n : ℚ) * q) l) x = (q : ℝ) * E1 l x := by
  unfold F1 E1
  rw [evL_mapL (h := fun c : Int => (c : ℝ)) _ (q : ℝ) _ x l]
  intro c; push_cast; ring

theorem Aq_eval (u : ℝ) :
    F1 Aq u = ∑ l ∈ Finset.range 43, a10 l * gegenbauer 10 l u := by
  unfold Aq
  rw [(qhom1 u).rsum]
  apply Finset.sum_congr rfl
  intro l _
  rw [F1_mul_const, F1_Prec]; rfl

theorem pair_bridge : ∀ u : ℝ,
    1 + (∑ l ∈ Finset.range 43, a10 l * gegenbauer 10 l u) + 2 * b01 + b11 +
        3 * threePointSym 10 21 22 D10 g10 u u 1 =
      eval1 q10 ((u + 1) / 2) / den1 := by
  intro u
  set x := (u + 1) / 2 with hx
  have hs := tri_bridge u u 1
  rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, eval3_eq, E3_diag] at hs
  have hh := qhom1 x
  have hc := hh.eq_of_isZero (mapL (fun n : Int => (n : ℚ) * (1 / (den1 : ℚ))) q10)
    (addL ratOps [1 + 2 * b01q - 2 * b11q]
      (addL ratOps (shiftL ratOps Aq) (mapL (fun n : Int => (n : ℚ) * (3 / (den10 : ℚ))) dgQ))) pairCheck_ok
  rw [F1_mapInt, show addL ratOps = qops1.add from rfl, hh.add, hh.add, F1_mapInt,
    show F1 (shiftL ratOps Aq) x = F1 Aq (2 * x - 1) from evL_shiftL isHom_rat x Aq] at hc
  have hu : 2 * x - 1 = u := by rw [hx]; ring
  rw [hu, Aq_eval] at hc
  have hconst : F1 [1 + 2 * b01q - 2 * b11q] x = 1 + 2 * b01 - 2 * b11 := by
    simp [F1, b01, b11]
  rw [hconst] at hc
  rw [eval1_eq]
  have hd1 : (den1 : ℝ) ≠ 0 := by exact_mod_cast den_pos.2.1.ne'
  have hd10 : (den10 : ℝ) ≠ 0 := by exact_mod_cast den_pos.1.ne'
  push_cast at hc
  rw [← hx] at hs
  have hS : threePointSym 10 21 22 D10 g10 u u 1 = E1 dgQ x / den10 - b11 := by linarith
  rw [hS, show E1 q10 x / (den1 : ℝ) = 1 / (den1 : ℝ) * E1 q10 x by ring, hc]
  ring

theorem strict10 :
    1 + (∑ l ∈ Finset.range 43, a10 l) + b00 + (∑ c : Fin 22, D10 0 c * (g10 0 c 1) ^ 2) <
      (552 : ℝ) + 1 := by
  have hY := Y_eq 0 1 1
  have hsq : ∑ c : Fin 22, D10 0 c * (g10 0 c 1) ^ 2 = ∑ c : Fin 22, D10 0 c * g10 0 c 1 * g10 0 c 1 := by
    apply Finset.sum_congr rfl; intro c _; ring
  have hC : P2 (Yk 0) 1 1 = ((sumI (mapL sumI (YC 0)) : Int) : ℝ) := by
    rw [← (phom2 1 1).eq_of_isZero _ _ (all_range cY 0 (by norm_num)), CPY, P2_ofI, ← E1_one]
    unfold E2 E1
    rw [evL_mapL (h := fun r => E1 r 1) _ 1 (fun r => by simp [E1_one]) 1 _]
    simp [E1]
  have ha : (∑ l ∈ Finset.range 43, a10 l) = ((rsum ratOps (fun l => a10q.getD l 0) 43 : ℚ) : ℝ) := by
    rw [isHom_rat.rsum]; rfl
  have hq : objQ < 553 := of_decide_eq_true objQ_lt
  have hq' : ((objQ : ℚ) : ℝ) < 553 := by exact_mod_cast hq
  rw [hsq, hY, hC, ha]
  unfold objQ at hq'
  push_cast at hq'
  unfold b00
  linarith

theorem a10_nonneg : ∀ l, l ≤ 2 * 21 → 0 ≤ a10 l := by
  intro l _
  have h := List.all_eq_true.mp a_check
  unfold a10
  have : 0 ≤ a10q.getD l 0 := by
    rw [List.getD_eq_getElem?_getD]
    cases hl : a10q[l]? with
    | none => simp
    | some q =>
      have hm : q ∈ a10q := List.mem_of_getElem? hl
      simpa using h q hm
  exact_mod_cast this

theorem D10_nonneg : ∀ k, k ≤ 21 → ∀ c : Fin 22, 0 ≤ D10 k c :=
  fun _ _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem b_facts : 0 ≤ b00 ∧ 0 ≤ b11 ∧ b01 ^ 2 ≤ b00 * b11 := by
  have h := of_decide_eq_true b_check
  obtain ⟨h1, h2, h3⟩ := h
  unfold b00 b01 b11
  refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

theorem b00_nonneg : 0 ≤ b00 := b_facts.1
theorem b11_nonneg : 0 ≤ b11 := b_facts.2.1
theorem b01_sq_le : b01 ^ 2 ≤ b00 * b11 := b_facts.2.2

end LeapsInBounds.Proofs.KissingNumber10Upper552.Data
