import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.RootDefs
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.Cube
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
open Finset
theorem sumZ_eq (f : ℕ → ℤ) (n : ℕ) : sumZ f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumZ, ih, sum_range_succ]
theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, ih, Nat.factorial_succ]
theorem Wt_mul (m i j : ℕ) (hj : j ≤ m) :
    (Wt m i j : ℝ) * (m.choose j : ℝ) = (i.choose j : ℝ) * (m.factorial : ℝ) := by
  unfold Wt
  simp only [fact_eq]
  split_ifs with h
  · have h1 : i.factorial = i.choose j * j.factorial * (i - j).factorial :=
      (Nat.choose_mul_factorial_mul_factorial h).symm
    have h2 : i.factorial * (m - j).factorial / (i - j).factorial = i.choose j * j.factorial * (m - j).factorial := by
      rw [h1, show i.choose j * j.factorial * (i - j).factorial * (m - j).factorial =
        (i.choose j * j.factorial * (m - j).factorial) * (i - j).factorial by ring]
      exact Nat.mul_div_cancel _ (Nat.factorial_pos _)
    rw [h2]
    have h3 : m.choose j * j.factorial * (m - j).factorial = m.factorial := Nat.choose_mul_factorial_mul_factorial hj
    rw [← h3]; push_cast; ring
  · push Not at h; rw [Nat.choose_eq_zero_of_lt h]; simp
theorem mono_W (m j : ℕ) (hj : j ≤ m) (s : ℝ) :
    s ^ j = ∑ i ∈ range (m + 1), ((Wt m i j : ℝ) / m.factorial) * bb m i s := by
  have hc : (0 : ℝ) < m.choose j := by exact_mod_cast Nat.choose_pos hj
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h := mono_bern m j hj s
  have : ∀ i ∈ range (m + 1), ((Wt m i j : ℝ) / m.factorial) * bb m i s =
      (i.choose j : ℝ) * bb m i s / m.choose j := by
    intro i _
    have := Wt_mul m i j hj
    field_simp
    linear_combination (bb m i s) * this
  rw [sum_congr rfl this, ← sum_div, ← h]
  field_simp
theorem conv1 (m : ℕ) (A : ℕ → ℝ) (s : ℝ) :
    ∑ i ∈ range (m + 1), A i * s ^ i =
      ∑ i' ∈ range (m + 1), (∑ i ∈ range (m + 1), ((Wt m i' i : ℝ) / m.factorial) * A i) * bb m i' s := by
  have : ∀ i ∈ range (m + 1), A i * s ^ i =
      ∑ i' ∈ range (m + 1), ((Wt m i' i : ℝ) / m.factorial) * A i * bb m i' s := by
    intro i hi
    rw [mono_W m i (by simp at hi; omega), mul_sum]
    exact sum_congr rfl fun i' _ => by ring
  rw [sum_congr rfl this, sum_comm]
  exact sum_congr rfl fun i' _ => by rw [sum_mul]
theorem eval1_sum (l : IPoly1) (N : ℕ) (h : l.length ≤ N) (z : ℝ) :
    eval1 l z = ∑ k ∈ range N, (l.getD k 0 : ℝ) * z ^ k := by
  induction l generalizing N with
  | nil => simp [eval1]
  | cons c l ih =>
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at h; omega⟩
    have e : eval1 (c :: l) z = c + z * eval1 l z := by simp [eval1, List.foldr]
    rw [e, ih N' (by simp at h; omega), sum_range_succ', mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun k _ => by ring
theorem eval2_sum (l : IPoly2) (N1 N2 : ℕ) (h1 : l.length ≤ N1) (h2 : ∀ r ∈ l, r.length ≤ N2) (y z : ℝ) :
    eval2 l y z = ∑ j ∈ range N1, ∑ k ∈ range N2, (((l.getD j []).getD k 0 : ℤ) : ℝ) * y ^ j * z ^ k := by
  induction l generalizing N1 with
  | nil => simp [eval2]
  | cons r l ih =>
    obtain ⟨N', rfl⟩ : ∃ N', N1 = N' + 1 := ⟨N1 - 1, by simp at h1; omega⟩
    have e : eval2 (r :: l) y z = eval1 r z + y * eval2 l y z := by simp [eval2, List.foldr]
    rw [e, ih N' (by simp at h1; omega) (fun r' hr' => h2 r' (by simp [hr'])), sum_range_succ',
      eval1_sum r N2 (h2 r (by simp)), mul_sum, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
theorem eval3_sum (l : IPoly3) (N0 N1 N2 : ℕ) (h0 : l.length ≤ N0)
    (h : ∀ r ∈ l, r.length ≤ N1 ∧ ∀ c ∈ r, c.length ≤ N2) (x y z : ℝ) :
    eval3 l x y z = ∑ i ∈ range N0, ∑ j ∈ range N1, ∑ k ∈ range N2,
      (coef l i j k : ℝ) * x ^ i * y ^ j * z ^ k := by
  unfold coef
  induction l generalizing N0 with
  | nil => simp [eval3]
  | cons s l ih =>
    obtain ⟨N', rfl⟩ : ∃ N', N0 = N' + 1 := ⟨N0 - 1, by simp at h0; omega⟩
    have e : eval3 (s :: l) x y z = eval2 s y z + x * eval3 l x y z := by simp [eval3, List.foldr]
    rw [e, ih N' (by simp at h0; omega) (fun r' hr' => h r' (by simp [hr'])), sum_range_succ',
      eval2_sum s N1 N2 (h s (by simp)).1 (h s (by simp)).2, mul_sum, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
theorem shapeOK_spec {Q : IPoly3} {m0 m1 m2 : ℕ} (h : shapeOK Q m0 m1 m2 = true) :
    Q.length ≤ m0 + 1 ∧ ∀ r ∈ Q, r.length ≤ m1 + 1 ∧ ∀ c ∈ r, c.length ≤ m2 + 1 := by
  unfold shapeOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1, fun r hr => ⟨(h.2 r hr).1, fun c hc => (h.2 r hr).2 c hc⟩⟩
theorem T1_eq (Q : IPoly3) (m0 i' j k : ℕ) :
    (T1 Q m0 i' j k : ℝ) / m0.factorial =
      ∑ i ∈ range (m0 + 1), ((Wt m0 i' i : ℝ) / m0.factorial) * (coef Q i j k : ℝ) := by
  unfold T1; rw [sumZ_eq]; push_cast; rw [sum_div]; exact sum_congr rfl fun i _ => by ring
theorem T2_eq (Q : IPoly3) (m0 m1 i' j' k : ℕ) :
    (T2 Q m0 m1 i' j' k : ℝ) / (m0.factorial * m1.factorial) =
      ∑ j ∈ range (m1 + 1), ((Wt m1 j' j : ℝ) / m1.factorial) * ((T1 Q m0 i' j k : ℝ) / m0.factorial) := by
  unfold T2; rw [sumZ_eq]; push_cast; rw [sum_div]; exact sum_congr rfl fun i _ => by ring
theorem T3_eq (Q : IPoly3) (m0 m1 m2 i' j' k' : ℕ) :
    (T3 Q m0 m1 m2 i' j' k' : ℝ) / (m0.factorial * m1.factorial * m2.factorial) =
      ∑ k ∈ range (m2 + 1), ((Wt m2 k' k : ℝ) / m2.factorial) *
        ((T2 Q m0 m1 i' j' k : ℝ) / (m0.factorial * m1.factorial)) := by
  unfold T3; rw [sumZ_eq]; push_cast; rw [sum_div]; exact sum_congr rfl fun i _ => by ring
theorem eval3_bern (Q : IPoly3) (m0 m1 m2 : ℕ) (hs : shapeOK Q m0 m1 m2 = true) (x y z : ℝ) :
    eval3 Q x y z = ∑ i ∈ range (m0 + 1), ∑ j ∈ range (m1 + 1), ∑ k ∈ range (m2 + 1),
      ((T3 Q m0 m1 m2 i j k : ℝ) / (m0.factorial * m1.factorial * m2.factorial)) *
        (bb m0 i x * bb m1 j y * bb m2 k z) := by
  obtain ⟨h0, h⟩ := shapeOK_spec hs
  rw [eval3_sum Q (m0 + 1) (m1 + 1) (m2 + 1) h0 h]
  have sx : ∑ i ∈ range (m0 + 1), ∑ j ∈ range (m1 + 1), ∑ k ∈ range (m2 + 1),
      (coef Q i j k : ℝ) * x ^ i * y ^ j * z ^ k =
      ∑ i' ∈ range (m0 + 1), (∑ j ∈ range (m1 + 1), ∑ k ∈ range (m2 + 1),
        ((T1 Q m0 i' j k : ℝ) / m0.factorial) * y ^ j * z ^ k) * bb m0 i' x := by
    have e1 : ∑ i ∈ range (m0 + 1), ∑ j ∈ range (m1 + 1), ∑ k ∈ range (m2 + 1),
        (coef Q i j k : ℝ) * x ^ i * y ^ j * z ^ k = ∑ i ∈ range (m0 + 1),
        (∑ j ∈ range (m1 + 1), ∑ k ∈ range (m2 + 1), (coef Q i j k : ℝ) * y ^ j * z ^ k) * x ^ i := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul]; refine sum_congr rfl fun j _ => ?_
      rw [sum_mul]; exact sum_congr rfl fun k _ => by ring
    rw [e1, conv1]
    refine sum_congr rfl fun i' _ => ?_
    congr 1
    simp only [T1_eq, sum_mul, mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
  have sy : ∀ i', ∑ j ∈ range (m1 + 1), ∑ k ∈ range (m2 + 1),
      ((T1 Q m0 i' j k : ℝ) / m0.factorial) * y ^ j * z ^ k =
      ∑ j' ∈ range (m1 + 1), (∑ k ∈ range (m2 + 1),
        ((T2 Q m0 m1 i' j' k : ℝ) / (m0.factorial * m1.factorial)) * z ^ k) * bb m1 j' y := by
    intro i'
    have e1 : ∑ j ∈ range (m1 + 1), ∑ k ∈ range (m2 + 1),
        ((T1 Q m0 i' j k : ℝ) / m0.factorial) * y ^ j * z ^ k = ∑ j ∈ range (m1 + 1),
        (∑ k ∈ range (m2 + 1), ((T1 Q m0 i' j k : ℝ) / m0.factorial) * z ^ k) * y ^ j := by
      refine sum_congr rfl fun j _ => ?_
      rw [sum_mul]; exact sum_congr rfl fun k _ => by ring
    rw [e1, conv1]
    refine sum_congr rfl fun j' _ => ?_
    congr 1
    simp only [T2_eq, sum_mul, mul_sum]
    rw [sum_comm]; exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
  have sz : ∀ i' j', ∑ k ∈ range (m2 + 1),
      ((T2 Q m0 m1 i' j' k : ℝ) / (m0.factorial * m1.factorial)) * z ^ k =
      ∑ k' ∈ range (m2 + 1), ((T3 Q m0 m1 m2 i' j' k' : ℝ) /
        (m0.factorial * m1.factorial * m2.factorial)) * bb m2 k' z := by
    intro i' j'
    rw [conv1]
    refine sum_congr rfl fun k' _ => ?_
    rw [T3_eq]
  rw [sx]
  refine sum_congr rfl fun i _ => ?_
  rw [sy, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [sz, sum_mul, sum_mul]
  exact sum_congr rfl fun k _ => by ring
theorem ceilDiv_ge (x : ℤ) (d : ℕ) (hd : 0 < d) : (x : ℝ) / d ≤ (ceilDiv x d : ℝ) := by
  unfold ceilDiv
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have h := Int.ediv_mul_le (-x) hd'
  have h2 : x ≤ -((-x) / (d : ℤ)) * d := by linarith
  have h3 : (x : ℝ) ≤ ((-((-x) / (d : ℤ)) : ℤ) : ℝ) * (d : ℝ) := by exact_mod_cast h2
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hdr]
  exact h3
theorem prow_eq (V : ℕ) (g : ℕ → ℕ) : ∀ c s, prow V g s c = ∑ k ∈ range c, g (s + k) * 2 ^ (k * V)
  | 0, s => by simp [prow]
  | c + 1, s => by
    rw [prow, prow_eq V g c (s + 1), sum_range_succ', Nat.shiftLeft_eq, sum_mul]
    simp only [add_zero, zero_mul, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [show s + 1 + k = s + (k + 1) by ring, mul_assoc, ← pow_add]
    congr 2; ring
theorem allB_spec (p : ℕ → Bool) : ∀ n, allB p n = true → ∀ i < n, p i = true
  | 0, _ => fun i hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [allB, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact allB_spec p n h.1 i hi
    · exact h.2
def rfFlat (Q : IPoly3) (m0 m1 m2 E N K : ℕ) (φ : ℕ) : ℕ :=
  (rfI Q m0 m1 m2 E N K (φ / (m2 + 1) / (m1 + 1)) (φ / (m2 + 1) % (m1 + 1)) (φ % (m2 + 1))).toNat
theorem rfFlat_fl (Q : IPoly3) (L : Lay) (E N K i j k : ℕ) (hj : j < L.m1 + 1) (hk : k < L.m2 + 1) :
    rfFlat Q L.m0 L.m1 L.m2 E N K (fl L i j k) = (rfI Q L.m0 L.m1 L.m2 E N K i j k).toNat := by
  unfold rfFlat fl
  have e1 : ((i * (L.m1 + 1) + j) * (L.m2 + 1) + k) / (L.m2 + 1) = i * (L.m1 + 1) + j := by
    rw [show (i * (L.m1 + 1) + j) * (L.m2 + 1) + k = k + (L.m2 + 1) * (i * (L.m1 + 1) + j) by ring,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hk, zero_add]
  have e2 : ((i * (L.m1 + 1) + j) * (L.m2 + 1) + k) % (L.m2 + 1) = k := by
    rw [show (i * (L.m1 + 1) + j) * (L.m2 + 1) + k = k + (L.m2 + 1) * (i * (L.m1 + 1) + j) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  have e3 : (i * (L.m1 + 1) + j) / (L.m1 + 1) = i := by
    rw [show i * (L.m1 + 1) + j = j + (L.m1 + 1) * i by ring, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hj, zero_add]
  have e4 : (i * (L.m1 + 1) + j) % (L.m1 + 1) = j := by
    rw [show i * (L.m1 + 1) + j = j + (L.m1 + 1) * i by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  rw [e1, e2, e3, e4]
theorem rootX_eq (Q : IPoly3) (L : Lay) (E N K : ℕ) :
    rootX Q L.V L.m0 L.m1 L.m2 E N K = packF L.V (rfFlat Q L.m0 L.m1 L.m2 E N K) L.F := by
  unfold rootX slabX packF Lay.F
  rw [prow_eq, sum_range_mul', sum_range_mul']
  refine sum_congr rfl fun i _ => ?_
  rw [prow_eq, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [prow_eq, sum_mul, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  simp only [mem_range, zero_add] at hj hk ⊢
  have := rfFlat_fl Q L E N K i j k hj hk
  unfold fl at this
  rw [this, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  congr 2; ring
theorem root_inv (L : Lay) (Q : IPoly3) (E N K : ℕ) (hs : shapeOK Q L.m0 L.m1 L.m2 = true)
    (hok : allB (fun i => slabOK Q L.B L.m0 L.m1 L.m2 E N K i) (L.m0 + 1) = true) :
    Inv L K (fun x y z => (2 ^ E / 2 ^ N : ℝ) * eval3 Q x y z) (rootX Q L.V L.m0 L.m1 L.m2 E N K) := by
  have hok' : ∀ i < L.m0 + 1, ∀ j < L.m1 + 1, ∀ k < L.m2 + 1,
      0 ≤ rfI Q L.m0 L.m1 L.m2 E N K i j k ∧ rfI Q L.m0 L.m1 L.m2 E N K i j k < 2 ^ L.B := by
    intro i hi j hj k hk
    have h1 := allB_spec _ _ hok i hi
    unfold slabOK at h1
    have h2 := allB_spec _ _ h1 j hj
    have h3 := allB_spec _ _ h2 k hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    exact h3
  refine ⟨rfFlat Q L.m0 L.m1 L.m2 E N K, rootX_eq Q L E N K, ?_, ?_⟩
  · intro φ hφ
    have hφ' : φ < (L.m0 + 1) * (L.m1 + 1) * (L.m2 + 1) := hφ
    obtain ⟨i, j, k, hi, hj, hk, rfl⟩ := digit_exists hφ'
    have e : i * ((L.m1 + 1) * (L.m2 + 1)) + j * (L.m2 + 1) + k = fl L i j k := by unfold fl; ring
    rw [e, rfFlat_fl Q L E N K i j k hj hk]
    obtain ⟨a1, a2⟩ := hok' i hi j hj k hk
    have : ((rfI Q L.m0 L.m1 L.m2 E N K i j k).toNat : ℤ) < 2 ^ L.B := by rw [Int.toNat_of_nonneg a1]; exact a2
    exact_mod_cast this
  · intro s0 s1 s2 h0 h1 h2
    show (2 ^ E / 2 ^ N : ℝ) * eval3 Q s0 s1 s2 ≤ _
    rw [eval3_bern Q L.m0 L.m1 L.m2 hs, mul_sum]
    unfold bsum
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]; refine sum_le_sum fun j hj => ?_
    rw [mul_sum]; refine sum_le_sum fun k hk => ?_
    simp only [mem_range] at hi hj hk
    rw [rfFlat_fl Q L E N K i j k hj hk]
    have hw : 0 ≤ bb L.m0 i s0 * bb L.m1 j s1 * bb L.m2 k s2 :=
      mul_nonneg (mul_nonneg (bb_nonneg _ _ h0.1 h0.2) (bb_nonneg _ _ h1.1 h1.2)) (bb_nonneg _ _ h2.1 h2.2)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hw
    obtain ⟨a1, _⟩ := hok' i hi j hj k hk
    have hcast : (((rfI Q L.m0 L.m1 L.m2 E N K i j k).toNat : ℕ) : ℝ) = ((rfI Q L.m0 L.m1 L.m2 E N K i j k : ℤ) : ℝ) := by
      have := Int.toNat_of_nonneg a1
      exact_mod_cast this
    rw [hcast]
    unfold rfI
    push_cast
    have hD : 0 < fact L.m0 * fact L.m1 * fact L.m2 * 2 ^ N := by
      simp only [fact_eq]; positivity
    have := ceilDiv_ge (T3 Q L.m0 L.m1 L.m2 i j k * 2 ^ E) _ hD
    simp only [fact_eq] at this
    push_cast at this
    have e : (2 : ℝ) ^ E / 2 ^ N * ((T3 Q L.m0 L.m1 L.m2 i j k : ℝ) / (L.m0.factorial * L.m1.factorial * L.m2.factorial))
        = (T3 Q L.m0 L.m1 L.m2 i j k : ℝ) * 2 ^ E / (L.m0.factorial * L.m1.factorial * L.m2.factorial * 2 ^ N) := by
      field_simp
    rw [e]
    simp only [fact_eq] at *
    linarith
theorem eval3_DET (x y z : ℝ) : eval3 DETpoly x y z = detX x y z := by
  simp [eval3, eval2, eval1, DETpoly, detX]; ring
def lift1 (q : IPoly1) : IPoly3 := q.map (fun c => [[c]])
theorem eval3_lift1 (q : IPoly1) (x y z : ℝ) : eval3 (lift1 q) x y z = eval1 q x := by
  induction q with
  | nil => simp [lift1, eval3, eval1]
  | cons c q ih =>
    have e1 : eval3 (lift1 (c :: q)) x y z = eval2 [[c]] y z + x * eval3 (lift1 q) x y z := by
      simp [lift1, eval3, List.foldr]
    rw [e1, ih]; simp [eval1, eval2, List.foldr]
end LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
