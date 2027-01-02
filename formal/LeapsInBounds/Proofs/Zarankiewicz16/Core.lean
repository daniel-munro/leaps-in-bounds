import LeapsInBounds.Proofs.Zarankiewicz16.Out
import LeapsInBounds.Proofs.Zarankiewicz16.PopE

namespace LeapsInBounds.Proofs.Zarankiewicz16
namespace Karp
open Z16 Z16Core Z16Core.Rect
noncomputable def tag (A : Nat) : Nat := Nat.add (Nat.mul A 18446744073709551616) (Nat.mod A 2305843009213693951)
theorem tag_eq (A : Nat) : ∃ s, s < 2^64 ∧ tag A = 2^64 * A + s :=
  ⟨A % 2305843009213693951, Nat.lt_trans (Nat.mod_lt _ (by omega)) (by decide), by
    show A * 18446744073709551616 + A % 2305843009213693951 = 2^64 * A + _; rw [Nat.mul_comm A, show (2:Nat)^64 = 18446744073709551616 by decide]⟩
noncomputable def hits (m A J : Nat) : Nat :=
  over 32 (Nat.add m 2) (pcnt (Nat.land A (Nat.mul J (Nat.mul (rep 32 m) 18446744073709551616))) 5 (Nat.add m 2)) 4
theorem hits_four {m A J : Nat} (hJ : J < 2^32) (h : hits m (tag A) J ≠ 0) : ∃ i < m, Four (fld 32 A i) J := by
  obtain ⟨s, sl, e⟩ := tag_eq A
  have r1 : ∀ n b, (J * ones 32 n).testBit b = (decide (b/32 < n) && J.testBit (b%32)) := fun n b => rep_bit hJ (by omega) n b
  have E : hits m (tag A) J = meets 5 (m+2) 4 (2^64 * A) J := by
    have X : Nat.land (tag A) (Nat.mul J (Nat.mul (rep 32 m) 18446744073709551616)) = Nat.land (2^64 * A) (Nat.mul J (rep (Nat.pow 2 5) (m+2))) := by
      apply Nat.eq_of_testBit_eq; intro b
      show (tag A &&& (J * (rep 32 m * 18446744073709551616))).testBit b = ((2^64 * A) &&& (J * rep 32 (m+2))).testBit b
      rw [rep_eq (by omega), rep_eq (by omega), e, Nat.testBit_and, Nat.testBit_and, Nat.add_comm, split_bit sl, r1, ← Nat.mul_assoc,
        show (18446744073709551616 : Nat) = 2^64 by decide, Nat.mul_comm _ (2^64), Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, r1]
      by_cases c : b < 64
      · simp [c, Nat.not_le.mpr c]
      · have c' : 64 ≤ b := by omega
        rw [ite_eq_right c]
        simp only [c', decide_true, Bool.true_and]
        congr 2
        · rw [decide_eq_decide]; omega
        · congr 1; omega
    unfold hits meets; rw [X]
  rw [E] at h
  obtain ⟨i, hi, r1', r2, r3, r4, a, b, c, ⟨d1, d2, d3, d4⟩, f⟩ := meets_four (by omega) (by exact hJ) h
  have get : ∀ r, (fld (2^5) (2^64 * A) i).testBit r = true → 2 ≤ i ∧ (fld 32 A (i-2)).testBit r = true := by
    intro r hr
    rw [fld_bit, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq] at hr
    have := hr.2.1
    have two : 2 ≤ i := by have := hr.1; omega
    refine ⟨two, ?_⟩
    rw [fld_bit]
    have e : 32*(i-2)+r = 2^5*i+r-64 := by omega
    rw [e, hr.2.2]; simpa using hr.1
  exact ⟨i-2, by have := (get _ d1).1; omega, r1', r2, r3, r4, a, b, c, ⟨(get _ d1).2, (get _ d2).2, (get _ d3).2, (get _ d4).2⟩, f⟩
theorem fld_tag (A t : Nat) : fld 32 (tag A) (Nat.add t 2) = fld 32 A t := by
  obtain ⟨s, sl, e⟩ := tag_eq A
  apply Nat.eq_of_testBit_eq; intro b
  show (fld 32 (tag A) (t+2)).testBit b = _
  rw [fld_bit, fld_bit, e, Nat.add_comm (2^64*A), split_bit sl, ite_eq_right (by omega)]
  congr 2; omega
section
variable (n : Nat → Nat)
noncomputable def cnt3 : Nat → Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat) (fun _ _ _ o3 => o3)
    (fun _ ih V o1 o2 o3 => top V o3 fun r V => force (n r) fun m => force (Nat.lor o3 (Nat.land o2 m)) fun o3 =>
      force (Nat.lor o2 (Nat.land o1 m)) fun o2 => force (Nat.lor o1 m) fun o1 => ih V o1 o2 o3)
noncomputable def three (V : Nat) : Nat := cnt3 n 16 V 0 0 0
noncomputable def low4 (V : Nat) : Nat :=
  top V 0 fun r1 V => top V 0 fun r2 V => top V 0 fun r3 V => top V 0 fun r4 _ =>
    Nat.land (Nat.land (Nat.land (n r1) (n r2)) (n r3)) (n r4)
def In3 (V i b : Nat) : Prop := ∃ r1 r2 r3 : Nat, r2 < r1 ∧ r3 < r2 ∧ r1 < b ∧
  (V.testBit r1 = true ∧ V.testBit r2 = true ∧ V.testBit r3 = true) ∧
  ((n r1).testBit i = true ∧ (n r2).testBit i = true ∧ (n r3).testBit i = true)
theorem cnt3_bit {V0 i : Nat} : ∀ f V o1 o2 o3 b, V < 2^15 → (∀ s, V.testBit s = true → b ≤ s ∧ V0.testBit s = true) →
      (o1.testBit i = true → ∃ r, r < b ∧ V0.testBit r = true ∧ (n r).testBit i = true) →
      (o2.testBit i = true → ∃ r1 r, r1 < r ∧ r < b ∧ V0.testBit r1 = true ∧ V0.testBit r = true ∧
        (n r1).testBit i = true ∧ (n r).testBit i = true) →
      (o3.testBit i = true → ∃ b, In3 n V0 i b) →
      (cnt3 n f V o1 o2 o3).testBit i = true → ∃ b, In3 n V0 i b := by
  intro f
  induction f with
  | zero => intro V o1 o2 o3 b _ _ _ _ h3 h; exact h3 h
  | succ f ih =>
    intro V o1 o2 o3 b lV hV h1 h2 h3 h
    have h : (top V o3 fun r V => force (n r) fun m => force (Nat.lor o3 (Nat.land o2 m)) fun o3 =>
      force (Nat.lor o2 (Nat.land o1 m)) fun o2 => force (Nat.lor o1 m) fun o1 => cnt3 n f V o1 o2 o3).testBit i = true := h
    rcases top_cases V o3 (fun r V => force (n r) fun m => force (Nat.lor o3 (Nat.land o2 m)) fun o3 =>
      force (Nat.lor o2 (Nat.land o1 m)) fun o2 => force (Nat.lor o1 m) fun o1 => cnt3 n f V o1 o2 o3) lV with q | ⟨r, V', q, lV', hr, hV'⟩
    · rw [q] at h; exact h3 h
    · rw [q] at h; simp only [force_eq] at h
      have ⟨rb, r0⟩ := hV r hr
      have orand : ∀ a b m : Nat, (Nat.lor a (Nat.land b m)).testBit i = (a.testBit i || (b.testBit i && m.testBit i)) := by
        intro a b m; show (a ||| (b &&& m)).testBit i = _; rw [Nat.testBit_or, Nat.testBit_and]
      refine ih V' _ _ _ (r+1) lV' (fun s hs => ⟨(hV' s hs).1, (hV s (hV' s hs).2).2⟩) ?_ ?_ ?_ h
      · intro hh
        have hh : (o1 ||| n r).testBit i = true := hh
        rw [Nat.testBit_or, Bool.or_eq_true] at hh
        rcases hh with hh | hh
        · obtain ⟨s, a, b, c⟩ := h1 hh; exact ⟨s, by omega, b, c⟩
        · exact ⟨r, by omega, r0, hh⟩
      · intro hh
        rw [orand, Bool.or_eq_true, Bool.and_eq_true] at hh
        rcases hh with hh | ⟨hh, g⟩
        · obtain ⟨s, t, a, b, c⟩ := h2 hh; exact ⟨s, t, a, by omega, c⟩
        · obtain ⟨s, a, b, c⟩ := h1 hh; exact ⟨s, r, by omega, by omega, b, r0, c, g⟩
      · intro hh
        rw [orand, Bool.or_eq_true, Bool.and_eq_true] at hh
        rcases hh with hh | ⟨hh, g⟩
        · exact h3 hh
        · obtain ⟨s, t, a, b, c, c', d, d'⟩ := h2 hh
          exact ⟨r+1, r, t, s, by omega, a, by omega, ⟨r0, c', c⟩, g, d', d⟩
theorem three_bit {V i : Nat} (lV : V < 2^15) (h : (three n V).testBit i = true) : ∃ b, In3 n V i b :=
  cnt3_bit n 16 V 0 0 0 0 lV (fun s hs => ⟨Nat.zero_le _, hs⟩) (by simp) (by simp) (by simp) h
theorem low4_bit {V i : Nat} (lV : V < 2^15) (h : (low4 n V).testBit i = true) : ∃ r1 r2 r3 r4 : Nat, r2 < r1 ∧ r3 < r2 ∧ r4 < r3 ∧
      (V.testBit r1 = true ∧ V.testBit r2 = true ∧ V.testBit r3 = true ∧ V.testBit r4 = true) ∧
      ((n r1).testBit i = true ∧ (n r2).testBit i = true ∧ (n r3).testBit i = true ∧ (n r4).testBit i = true) := by
  unfold low4 at h
  rcases top_cases V 0 _ lV with q | ⟨r1, V1, q, l1, h1, g1⟩ <;> rw [q] at h
  · simp at h
  rcases top_cases V1 0 _ l1 with q | ⟨r2, V2, q, l2, h2, g2⟩ <;> rw [q] at h
  · simp at h
  rcases top_cases V2 0 _ l2 with q | ⟨r3, V3, q, l3, h3, g3⟩ <;> rw [q] at h
  · simp at h
  rcases top_cases V3 0 _ l3 with q | ⟨r4, V4, q, _, h4, g4⟩ <;> rw [q] at h
  · simp at h
  have h : (((n r1 &&& n r2) &&& n r3) &&& n r4).testBit i = true := h
  simp only [Nat.testBit_and, Bool.and_eq_true] at h
  have a2 := g1 _ h2; have b2 := g2 _ h3; have c2 := g3 _ h4
  exact ⟨r4, r3, r2, r1, c2.1, b2.1, a2.1, ⟨(g1 _ (g2 _ c2.2).2).2, (g1 _ b2.2).2, a2.2, h1⟩, h.2, h.1.2, h.1.1.2, h.1.1.1⟩
noncomputable def each3 (V b m : Nat) (ft : Nat → Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ U => U)
    (fun _ ih E U => isZero E U (force (Nat.sub E 1) fun p => force (Nat.sub (fld 32 V (Nat.add (ft (Nat.xor E p)) 2)) b) fun v => force (three n v) fun g =>
      force (Nat.xor U (Nat.land (Nat.land U m) g)) fun U => force (Nat.land E p) fun E => ih E U))
noncomputable def uz3 (ft : Nat → Nat) (N1 : List Nat) (o1 : Nat) (N : List Nat) (o full : Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) full (fun x a r => force x fun x =>
    force (Nat.land (thr (fun x => sigA N1 x o1) a) (sigA N1 x o1)) fun E =>
    force (tag (vp N o (x::a))) fun V => force (Nat.xor r (Nat.mod V 2305843009213693951)) fun U => each3 n V (Nat.pow 2 a.length) (n a.length) ft 200 E U)
end
theorem uz3_bit {n ft : Nat → Nat} {k full i o1 : Nat} {N1 : List Nat} (hi : 64 ≤ i) {l : List Nat} {y : Nat}
    (hf : full.testBit i = true) (hy : ∀ r < 15, (n r).testBit i = y.testBit r) :
    ∀ a : List Nat, a.length ≤ 15 →
      (¬ ∃ T ∈ l, ∃ r1 r2 r3 r4 : Nat, r2 < r1 ∧ r3 < r2 ∧ r4 < r3 ∧ r1 < a.length ∧
        (∀ r ∈ [r1,r2,r3,r4], y.testBit r = true ∧ ∀ j < k, T.testBit j = true → (rowAt a r).testBit j = true)) →
      (uz3 n ft N1 o1 ((List.range k).map (avoid 32 l)) (pack 32 (l.map fun _ => 1)) full a).testBit i = true := by
  intro a
  induction a with
  | nil => intro _ _; exact hf
  | cons x a ih =>
    intro len no
    have len' : a.length + 1 ≤ 15 := by simpa using len
    have prev := ih (by omega) (by
      rintro ⟨T, hT, r1, r2, r3, r4, a1, a2, a3, a4, h⟩
      refine no ⟨T, hT, r1, r2, r3, r4, a1, a2, a3, by simp; omega, ?_⟩
      intro r hr
      have lt : r < a.length := by simp at hr; omega
      rw [rowAt_cons x a r lt]; exact h r hr)
    have go : ∀ f E U, U.testBit i = true → (each3 n (tag (vp ((List.range k).map (avoid 32 l)) (pack 32 (l.map fun _ => 1)) (x::a)))
        (Nat.pow 2 a.length) (n a.length) ft f E U).testBit i = true := by
      intro f
      induction f with
      | zero => intro E U h; exact h
      | succ f ih =>
        intro E U h
        show (isZero E U (force (Nat.sub E 1) fun p => force (Nat.sub (fld 32 (tag (vp _ _ (x::a))) (Nat.add (ft (Nat.xor E p)) 2)) (Nat.pow 2 a.length)) fun v =>
          force (three n v) fun g => force (Nat.xor U (Nat.land (Nat.land U (n a.length)) g)) fun U => force (Nat.land E p) fun E =>
            each3 n _ (Nat.pow 2 a.length) (n a.length) ft f E U)).testBit i = true
        rw [isZero_eq]; split
        · exact h
        · simp only [force_eq, fld_tag]
          generalize ft (Nat.xor E (Nat.sub E 1)) = c
          have same : ∀ r, (fld 32 (vp ((List.range k).map (avoid 32 l)) (pack 32 (l.map fun _ => 1)) (x::a)) c).testBit r = true →
              ∃ T ∈ l, l[c]? = some T ∧ r < (x::a).length ∧ ∀ j < k, T.testBit j = true → (rowAt (x::a) r).testBit j = true :=
            fun r hr => vp_field' (by omega) (by simp; omega) hr
          apply ih
          generalize hv : fld 32 (vp ((List.range k).map (avoid 32 l)) (pack 32 (l.map fun _ => 1)) (x::a)) c = v at same ⊢
          show (U ^^^ ((U &&& n a.length) &&& three n (v - 2^a.length))).testBit i = true
          rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and, h]
          cases c1 : (n a.length).testBit i with
          | false => rfl
          | true =>
            cases c2 : (three n (v - 2^a.length)).testBit i with
            | false => rfl
            | true =>
              exfalso
              have lv : v < 2^(a.length+1) := by
                refine Nat.lt_pow_two_of_testBit _ fun r hr => ?_
                cases e : v.testBit r with
                | false => rfl
                | true => obtain ⟨_, _, _, h, _⟩ := same r e; simp at h; omega
              rw [Nat.pow_succ] at lv
              have lV : v - 2^a.length < 2^15 := by
                have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : a.length ≤ 15); omega
              obtain ⟨_, r1, r2, r3, a1, a2, _, ⟨b1, b2, b3⟩, d1, d2, d3⟩ := three_bit n lV c2
              have top : 2^a.length ≤ v := by
                apply Nat.le_of_not_lt; intro lt
                rw [Nat.sub_eq_zero_of_le (by omega)] at b1; simp at b1
              have sp : v = 2^a.length + (v - 2^a.length) := by omega
              have low : v - 2^a.length < 2^a.length := by omega
              have vt : v.testBit a.length = true := by rw [sp, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow low]; rfl
              have vr : ∀ r, (v - 2^a.length).testBit r = true → r < a.length ∧ v.testBit r = true := by
                intro r hr
                have lt : r < a.length := (Nat.pow_lt_pow_iff_right (by omega)).mp (Nat.lt_of_le_of_lt (Nat.ge_two_pow_of_testBit hr) low)
                exact ⟨lt, by rw [sp, Nat.testBit_two_pow_add_gt lt]; exact hr⟩
              obtain ⟨T0, m0, e0, l0, t0⟩ := same _ vt
              obtain ⟨T1, m1, e1, l1, t1⟩ := same r1 (vr _ b1).2
              obtain ⟨T2, m2, e2, l2, t2⟩ := same r2 (vr _ b2).2
              obtain ⟨T3, m3, e3, l3, t3⟩ := same r3 (vr _ b3).2
              rw [e0] at e1 e2 e3
              obtain rfl := Option.some.inj e1; obtain rfl := Option.some.inj e2; obtain rfl := Option.some.inj e3
              refine no ⟨T0, m0, a.length, r1, r2, r3, (vr _ b1).1, a1, a2, l0, ?_⟩
              intro r hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              have := (vr _ b1).1
              rcases hr with rfl | rfl | rfl | rfl
              · exact ⟨(hy _ (by omega)).symm.trans c1, t0⟩
              · exact ⟨(hy _ (by omega)).symm.trans d1, t1⟩
              · exact ⟨(hy _ (by omega)).symm.trans d2, t2⟩
              · exact ⟨(hy _ (by omega)).symm.trans d3, t3⟩
    have e : ∀ N o, uz3 n ft N1 o1 N o full (x::a) = force x (fun x =>
      force (Nat.land (thr (fun x => sigA N1 x o1) a) (sigA N1 x o1)) fun E =>
      force (tag (vp N o (x::a))) fun V => force (Nat.xor (uz3 n ft N1 o1 N o full a) (Nat.mod V 2305843009213693951)) fun U =>
        each3 n V (Nat.pow 2 a.length) (n a.length) ft 200 E U) := fun _ _ => rfl
    rw [e]; simp only [force_eq]
    apply go
    show (_ ^^^ (_ % 2305843009213693951)).testBit i = true
    have lt : ∀ v, v % 2305843009213693951 < 2^i := fun v =>
      Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.mod_lt v (by omega)) (by decide : 2305843009213693951 < 2^64)) (Nat.pow_le_pow_right (by omega) hi)
    rw [Nat.testBit_xor, prev, Nat.testBit_lt_two_pow (lt _)]; rfl
noncomputable def pk (n : Nat → Nat) (W2 : Nat) (gt Y : Nat → Nat) (test : Nat → Nat) (K : Nat → Bool) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) K
    (fun _ ih U => cond (Nat.blt U 18446744073709551616) true (force (Nat.sub U 18446744073709551616) fun p => force (Nat.land U p) fun U' =>
      force (Y (Nat.xor U p)) fun I => choose gt Y test (fun t I => force (Nat.land (fld 32 W2 (Nat.add t 2)) I) fun V => force (low4 n V) fun g =>
        force (Nat.xor U (Nat.land U g)) ih) 12 U' I 0))
noncomputable def mem (Y : Nat → Nat) (K : List Nat → Bool) : Nat → Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → List Nat → Bool) (fun _ _ => false)
    (fun _ ih U l => cond (Nat.blt U 18446744073709551616) (K l) (force (Nat.sub U 18446744073709551616) fun p => force (Y (Nat.xor U p)) fun y =>
      force (Nat.land U p) fun U => ih U (List.cons y l)))
noncomputable def extTo (q3 V z : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun r c => Nat.add c (cond (z.testBit r) 0 (isZero (hits q3 V (Nat.add z (Nat.pow 2 r))) 1 0)))
noncomputable def ext (q3 V z : Nat) : Nat := extTo q3 V z 15
noncomputable def low4m (V : Nat) : Nat :=
  top V 0 fun r1 V => top V 0 fun r2 V => top V 0 fun r3 V => top V 0 fun r4 _ =>
    Nat.add (Nat.add (Nat.add (Nat.pow 2 r1) (Nat.pow 2 r2)) (Nat.pow 2 r3)) (Nat.pow 2 r4)
noncomputable def dropQ (q : Nat) : List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat) List.nil
    (fun s _ r => cond (Nat.beq (Nat.land s q) q) r (List.cons s r))
noncomputable def apart (q2 W2 z : Nat) : List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat) List.nil (fun s _ r => isZero (hits q2 W2 (Nat.land z s)) (List.cons s r) r)
noncomputable def fastApart (q2 W2 : Nat) (gt : Nat → Nat) (y : Nat) : Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat) (fun l => l)
    (fun _ ih l => List.rec (motive := fun _ => List Nat) List.nil (fun t rest _ =>
      force (Nat.land y t) fun I => force (hits q2 W2 I) fun h =>
        isZero h (List.cons t (ih rest))
          (force (Nat.land (fld 32 W2 (Nat.add (gt h) 2)) I) fun V =>
            force (low4m V) fun q =>
              isZero q (ih rest) (ih (dropQ q rest)))) l)
noncomputable def cq (q2 W2 : Nat) (ex : Nat → Nat) : Nat → List Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => List Nat → Nat → Bool) (fun _ _ => false)
    (fun _ ih l k => List.rec (motive := fun _ => Bool) true (fun z l _ =>
      force (ex z) fun w => cond (Nat.ble w k) (cond (isZero (hits q2 W2 z) false true)
        (cond (force (Nat.sub k w) fun k => ih (apart q2 W2 z l) k) (ih l k) false) false) false) l)
def Cover (t : Nat) (l : List Nat) (y : Nat) : Prop := ∀ i (h : i < (subs 15 t).length),
  (∀ r, (subs 15 t)[i].testBit r = true → y.testBit r = true) → (subs 15 t)[i] ∈ l
def Clean (A y : Nat) : Prop := ¬ ∃ t, Four (fld 32 A t) y
def Far (A y y' : Nat) : Prop := ¬ ∃ t, ∃ r1 r2 r3 r4 : Nat, r2 < r1 ∧ r3 < r2 ∧ r4 < r3 ∧
  ((fld 32 A t).testBit r1 = true ∧ (fld 32 A t).testBit r2 = true ∧ (fld 32 A t).testBit r3 = true ∧ (fld 32 A t).testBit r4 = true) ∧
  (y.testBit r1 = true ∧ y.testBit r2 = true ∧ y.testBit r3 = true ∧ y.testBit r4 = true) ∧
  (y'.testBit r1 = true ∧ y'.testBit r2 = true ∧ y'.testBit r3 = true ∧ y'.testBit r4 = true)
theorem Far.symm {A y y' : Nat} (h : Far A y y') : Far A y' y := by
  rintro ⟨t, r1, r2, r3, r4, a, b, c, d, e, f⟩; exact h ⟨t, r1, r2, r3, r4, a, b, c, d, f, e⟩
theorem Far.mono {A y y' z z' : Nat} (h : Far A y y') (a : ∀ r, z.testBit r = true → y.testBit r = true)
    (b : ∀ r, z'.testBit r = true → y'.testBit r = true) : Far A z z' := by
  rintro ⟨t, r1, r2, r3, r4, a1, a2, a3, d, e, f⟩
  exact h ⟨t, r1, r2, r3, r4, a1, a2, a3, d, ⟨a _ e.1, a _ e.2.1, a _ e.2.2.1, a _ e.2.2.2⟩, ⟨b _ f.1, b _ f.2.1, b _ f.2.2.1, b _ f.2.2.2⟩⟩
theorem subs_card_gen : ∀ n t z, z ∈ subs n t → ((List.range n).filter fun r => z.testBit r).length ≤ t := by
  intro n
  induction n with
  | zero => intro t z hz; cases t <;> simp [subs] at hz ⊢
  | succ n ih =>
    intro t z hz
    cases t with
    | zero =>
      simp [subs] at hz; subst hz
      have : ((List.range (n+1)).filter fun r => (0:Nat).testBit r) = [] := by
        apply List.filter_eq_nil_iff.mpr; intro r _; simp
      rw [this]; simp
    | succ t =>
      simp only [subs, List.mem_append, List.mem_map] at hz
      rw [List.range_succ, List.filter_append, List.length_append]
      rcases hz with hz | ⟨y, hy, rfl⟩
      · have ly := subs_lt n (t+1) z hz
        have h1 := ih (t+1) z hz
        have h2 : z.testBit n = false := Nat.testBit_lt_two_pow ly
        simp [h2]; exact h1
      · have ly := subs_lt n t y hy
        have h1 := ih t y hy
        have same : ((List.range n).filter fun r => (2^n + y).testBit r) = (List.range n).filter fun r => y.testBit r := by
          apply List.filter_congr; intro r hr
          exact Nat.testBit_two_pow_add_gt (List.mem_range.mp hr) y
        have top : (2^n + y).testBit n = true := by rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ly]; rfl
        rw [same]; simp [top]; omega
theorem subs_card (t : Nat) : ∀ i (h : i < (subs 15 t).length), card (subs 15 t)[i] ≤ t :=
  fun i h => subs_card_gen 15 t _ (List.getElem_mem h)
theorem few {b : Nat} {ys : List Nat} (h : ∀ y ∈ ys, card y ≤ b) (k : Nat) : (ys.map card).sum ≤ ys.length * b + k := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have a := ih fun y hy => h y (by simp [hy])
    have c := h y (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
theorem add_bit {z m r : Nat} (h : z.testBit m = false) (ne : r ≠ m) : (z + 2^m).testBit r = z.testBit r := by
  have pos := Nat.pow_pos (n := m) (by omega : 0 < 2)
  have lt := Nat.mod_lt z pos
  have q0 : (z / 2^m) % 2 = 0 := by
    have : z.testBit m = decide ((z / 2^m) % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    rw [this, decide_eq_false_iff_not] at h; omega
  have e : z = z % 2^m + 2^m * (z / 2^m) := by have := Nat.mod_add_div z (2^m); omega
  have e' : z + 2^m = z % 2^m + 2^m * (z / 2^m + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  rw [e']; conv => rhs; rw [e]
  rw [split_bit lt, split_bit lt]; split
  · rfl
  · obtain ⟨s, hs⟩ : ∃ s, r - m = s + 1 := ⟨r-m-1, by omega⟩
    rw [hs, Nat.testBit_add_one, Nat.testBit_add_one]; congr 1; omega
theorem clean_hits {q3 A y z m : Nat} (cl : Clean A y) (lz : z < 2^15) (hm : m < 15) (e2 : z.testBit m = false) (e1 : y.testBit m = true)
    (sub : ∀ r, z.testBit r = true → y.testBit r = true) : hits q3 (tag A) (z + 2^m) = 0 := by
  apply Classical.byContradiction; intro ne
  have bit : ∀ r, (z + 2^m).testBit r = true → y.testBit r = true := by
    intro r hr
    by_cases rm : r = m
    · subst rm; exact e1
    · rw [add_bit e2 rm] at hr; exact sub r hr
  have lt : z + 2^m < 2^32 := by
    have : 2^m ≤ 2^14 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨t, ht, r1, r2, r3, r4, a1, a2, a3, d, e⟩ := hits_four lt ne
  exact cl ⟨t, r1, r2, r3, r4, a1, a2, a3, d, bit _ e.1, bit _ e.2.1, bit _ e.2.2.1, bit _ e.2.2.2⟩
theorem extTo_ge {q3 A y z : Nat} (cl : Clean A y) (zl : z < 2^15) (sub : ∀ r, z.testBit r = true → y.testBit r = true) : ∀ m, m ≤ 15 →
    ((List.range m).filter fun r => y.testBit r).length + 1 ≤ ((List.range m).filter fun r => z.testBit r).length + extTo q3 (tag A) z m := by
  intro m
  induction m with
  | zero => intro _; exact Nat.le_refl 1
  | succ m ih =>
    intro hm
    have a := ih (by omega)
    have s : extTo q3 (tag A) z (m+1) = extTo q3 (tag A) z m + cond (z.testBit m) 0 (isZero (hits q3 (tag A) (z + 2^m)) 1 0) := rfl
    rw [s, List.range_succ, List.filter_append, List.filter_append, List.length_append, List.length_append]
    cases e1 : y.testBit m with
    | false => simp [e1]; omega
    | true =>
      cases e2 : z.testBit m with
      | true => simp [e1, e2]; omega
      | false => rw [clean_hits cl zl (by omega) e2 e1 sub]; simp [e1, e2, isZero_eq]; omega
def Bounds (t A : Nat) (w : Nat → Nat) : Prop := ∀ y i, y < 2^15 → Clean A y → ∀ hi : i < (subs 15 t).length,
  (∀ r, (subs 15 t)[i].testBit r = true → y.testBit r = true) → card y ≤ (t - 1) + w (subs 15 t)[i]
theorem ext_ge {t q3 A : Nat} (ht : 1 ≤ t) : Bounds t A (ext q3 (tag A)) := by
  intro y i hy cl hi sub
  have c := subs_card t i hi
  have zl := subs_lt 15 t _ (List.getElem_mem hi)
  have := extTo_ge (q3 := q3) cl zl sub 15 (Nat.le_refl _)
  show _ ≤ (t - 1) + extTo q3 (tag A) _ 15
  unfold card at c ⊢; omega
private theorem bit_four_sum {r1 r2 r3 r4 : Nat} (a1 : r2 < r1) (a2 : r3 < r2) (a3 : r4 < r3) :
    let q := (((2^r4 + 2^r3) + 2^r2) + 2^r1)
    q.testBit r1 = true ∧ q.testBit r2 = true ∧ q.testBit r3 = true ∧ q.testBit r4 = true := by
  have pow_sum_lt : ∀ a b, a < b → 2^a < 2^b := fun _ _ h => Nat.pow_lt_pow_right (by omega) h
  have lt3 : 2^r4 < 2^r3 := pow_sum_lt _ _ a3
  have lt2 : 2^r4 + 2^r3 < 2^r2 := by
    have : 2^r3 + 2^r3 = 2^(r3+1) := by rw [Nat.pow_succ]; omega
    have : 2^(r3+1) ≤ 2^r2 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have lt1 : (2^r4 + 2^r3) + 2^r2 < 2^r1 := by
    have : 2^r2 + 2^r2 = 2^(r2+1) := by rw [Nat.pow_succ]; omega
    have : 2^(r2+1) ≤ 2^r1 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow lt1]; rfl
  · rw [Nat.add_comm _ (2^r1), Nat.testBit_two_pow_add_gt a1, Nat.add_comm _ (2^r2), Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow lt2]; rfl
  · rw [Nat.add_comm _ (2^r1), Nat.testBit_two_pow_add_gt (by omega), Nat.add_comm _ (2^r2), Nat.testBit_two_pow_add_gt a2,
        Nat.add_comm _ (2^r3), Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow lt3]; rfl
  · rw [Nat.add_comm _ (2^r1), Nat.testBit_two_pow_add_gt (by omega), Nat.add_comm _ (2^r2), Nat.testBit_two_pow_add_gt (by omega),
        Nat.add_comm _ (2^r3), Nat.testBit_two_pow_add_gt a3, Nat.testBit_two_pow_self]
theorem low4m_spec {V : Nat} (lV : V < 2^15) (hne : low4m V ≠ 0) :
    ∃ r1 r2 r3 r4 : Nat, r2 < r1 ∧ r3 < r2 ∧ r4 < r3 ∧
      (V.testBit r1 = true ∧ V.testBit r2 = true ∧ V.testBit r3 = true ∧ V.testBit r4 = true) ∧
      ((low4m V).testBit r1 = true ∧ (low4m V).testBit r2 = true ∧ (low4m V).testBit r3 = true ∧ (low4m V).testBit r4 = true) := by
  unfold low4m at hne ⊢
  rcases top_cases V 0 _ lV with q | ⟨r1, V1, q, l1, h1, g1⟩ <;> rw [q] at hne ⊢
  · exact (hne rfl).elim
  rcases top_cases V1 0 _ l1 with q | ⟨r2, V2, q, l2, h2, g2⟩ <;> rw [q] at hne ⊢
  · exact (hne rfl).elim
  rcases top_cases V2 0 _ l2 with q | ⟨r3, V3, q, l3, h3, g3⟩ <;> rw [q] at hne ⊢
  · exact (hne rfl).elim
  rcases top_cases V3 0 _ l3 with q | ⟨r4, V4, q, _, h4, g4⟩ <;> rw [q] at hne ⊢
  · exact (hne rfl).elim
  have a2 := g1 _ h2; have b2 := g2 _ h3; have c2 := g3 _ h4
  exact ⟨r4, r3, r2, r1, c2.1, b2.1, a2.1, ⟨(g1 _ (g2 _ c2.2).2).2, (g1 _ b2.2).2, a2.2, h1⟩, bit_four_sum c2.1 b2.1 a2.1⟩
theorem dropQ_mem {q s : Nat} {l : List Nat} (hs : s ∈ l) (h : Nat.land s q ≠ q) : s ∈ dropQ q l := by
  induction l with
  | nil => simp at hs
  | cons a l ih =>
    have e : dropQ q (a :: l) = cond (Nat.beq (Nat.land a q) q) (dropQ q l) (a :: dropQ q l) := rfl
    rw [e]
    rcases List.mem_cons.mp hs with rfl | hs
    · have hb : Nat.beq (Nat.land s q) q = false := by
        cases e' : Nat.beq (Nat.land s q) q with
        | false => rfl
        | true => exact (h (Nat.eq_of_beq_eq_true e')).elim
      rw [hb]; simp
    · cases Nat.beq (Nat.land a q) q with
      | true => exact ih hs
      | false => exact List.mem_cons_of_mem _ (ih hs)
theorem apart_mem {q2 W2 z s : Nat} {l : List Nat} (hs : s ∈ l) (h : hits q2 W2 (Nat.land z s) = 0) : s ∈ apart q2 W2 z l := by
  induction l with
  | nil => simp at hs
  | cons t l ih =>
    have e : apart q2 W2 z (t::l) = isZero (hits q2 W2 (Nat.land z t)) (t :: apart q2 W2 z l) (apart q2 W2 z l) := rfl
    rw [e, isZero_eq]
    rcases List.mem_cons.mp hs with rfl | hs
    · rw [ite_eq_left h]; simp
    · split
      · exact List.mem_cons_of_mem _ (ih hs)
      · exact ih hs
theorem fastApart_mem {q2 A2 : Nat} {gt : Nat → Nat} {y s : Nat} (hy : y < 2^15) (far : Far A2 y s) :
    ∀ f l, s ∈ l → s ∈ fastApart q2 (tag A2) gt y f l := by
  intro f; induction f with
  | zero => intro l hs; exact hs
  | succ f ih =>
    intro l hs
    cases l with
    | nil => simp at hs
    | cons t rest =>
      change s ∈ force (Nat.land y t) fun I => force (hits q2 (tag A2) I) fun h =>
        isZero h (List.cons t (fastApart q2 (tag A2) gt y f rest))
          (force (Nat.land (fld 32 (tag A2) (Nat.add (gt h) 2)) I) fun V =>
            force (low4m V) fun q =>
              isZero q (fastApart q2 (tag A2) gt y f rest) (fastApart q2 (tag A2) gt y f (dropQ q rest)))
      simp only [force_eq, fld_tag]
      rw [isZero_eq]; split
      · rcases List.mem_cons.mp hs with rfl | hs
        · simp
        · exact List.mem_cons_of_mem _ (ih rest hs)
      · rename_i hne
        have ne : s ≠ t := by
          intro e; subst e
          have lt : Nat.land y s < 2^32 := Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_lt_of_le hy (by decide))
          obtain ⟨t', _, r1, r2, r3, r4, b1, b2, b3, d, e'⟩ := hits_four lt hne
          have sp : ∀ r, (Nat.land y s).testBit r = true → y.testBit r = true ∧ s.testBit r = true := by
            intro r hr; have hr : (y &&& s).testBit r = true := hr; rw [Nat.testBit_and, Bool.and_eq_true] at hr; exact hr
          exact far ⟨t', r1, r2, r3, r4, b1, b2, b3, d,
            ⟨(sp _ e'.1).1, (sp _ e'.2.1).1, (sp _ e'.2.2.1).1, (sp _ e'.2.2.2).1⟩,
            ⟨(sp _ e'.1).2, (sp _ e'.2.1).2, (sp _ e'.2.2.1).2, (sp _ e'.2.2.2).2⟩⟩
        have hs' : s ∈ rest := (List.mem_cons.mp hs).resolve_left ne
        rw [isZero_eq]; split
        · exact ih rest hs'
        · rename_i qne
          refine ih (dropQ _ rest) (dropQ_mem hs' ?_)
          intro heq
          have lV : Nat.land (fld 32 A2 (gt (hits q2 (tag A2) (Nat.land y t)))) (Nat.land y t) < 2^15 :=
            Nat.lt_of_le_of_lt Nat.and_le_right (Nat.lt_of_le_of_lt Nat.and_le_left hy)
          obtain ⟨r1, r2, r3, r4, b1, b2, b3, hv, hq⟩ := low4m_spec lV qne
          have spV : ∀ r, (Nat.land (fld 32 A2 (gt (hits q2 (tag A2) (Nat.land y t)))) (Nat.land y t)).testBit r = true →
              (fld 32 A2 (gt (hits q2 (tag A2) (Nat.land y t)))).testBit r = true ∧ y.testBit r = true := by
            intro r hr
            have hr : (fld 32 A2 (gt (hits q2 (tag A2) (Nat.land y t))) &&& (y &&& t)).testBit r = true := hr
            rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hr
            exact ⟨hr.1, hr.2.1⟩
          have spS : ∀ r, (low4m (Nat.land (fld 32 A2 (gt (hits q2 (tag A2) (Nat.land y t)))) (Nat.land y t))).testBit r = true →
              s.testBit r = true := by
            intro r hr
            have : (s &&& low4m (Nat.land (fld 32 A2 (gt (hits q2 (tag A2) (Nat.land y t)))) (Nat.land y t))).testBit r = true := by
              rw [show (s &&& _) = Nat.land s _ from rfl, heq]; exact hr
            rw [Nat.testBit_and, Bool.and_eq_true] at this; exact this.1
          exact far ⟨gt (hits q2 (tag A2) (Nat.land y t)), r1, r2, r3, r4, b1, b2, b3,
            ⟨(spV _ hv.1).1, (spV _ hv.2.1).1, (spV _ hv.2.2.1).1, (spV _ hv.2.2.2).1⟩,
            ⟨(spV _ hv.1).2, (spV _ hv.2.1).2, (spV _ hv.2.2.1).2, (spV _ hv.2.2.2).2⟩,
            ⟨spS _ hq.1, spS _ hq.2.1, spS _ hq.2.2.1, spS _ hq.2.2.2⟩⟩
theorem cq_sound {t q2 A2 A3 : Nat} {ex : Nat → Nat} (ht : 1 ≤ t) (hx : Bounds t A3 ex) : ∀ f l k (ys : List Nat), cq q2 (tag A2) ex f l k = true →
    (∀ y ∈ ys, y < 2^15 ∧ Clean A3 y ∧ Cover t l y) → ys.Pairwise (Far A2) → (ys.map card).sum ≤ ys.length * (t - 1) + k := by
  have none : ∀ y, Cover t [] y → card y ≤ t - 1 := by
    intro y c; apply Nat.le_of_not_lt; intro lt
    have lt' : t ≤ ((List.range 15).filter fun r => y.testBit r).length := by unfold card at lt; omega
    obtain ⟨s, hs, sub⟩ := subs_cover 15 t y lt'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have := c i hi fun r hr => (sub r hr).2
    simp at this
  intro f
  induction f with
  | zero => intro l k ys h; simp [cq] at h
  | succ f ih =>
    intro l k ys h hy far
    cases l with
    | nil => exact few (fun y m => none y (hy y m).2.2) k
    | cons z l =>
      have h : force (ex z) (fun w => cond (Nat.ble w k) (cond (isZero (hits q2 (tag A2) z) false true)
        (cond (force (Nat.sub k w) fun k => cq q2 (tag A2) ex f (apart q2 (tag A2) z l) k) (cq q2 (tag A2) ex f l k) false) false) false) = true := h
      simp only [force_eq] at h
      obtain ⟨w1, h⟩ := cond_and h
      obtain ⟨w2, h⟩ := cond_and h
      obtain ⟨g1, g2⟩ := cond_and h
      have w1 := Nat.le_of_ble_eq_true w1
      have self : hits q2 (tag A2) z ≠ 0 := by
        intro e; rw [isZero_eq, ite_eq_left e] at w2; simp at w2
      by_cases some : ∃ y ∈ ys, ∃ i, ∃ hi : i < (subs 15 t).length, (subs 15 t)[i] = z ∧ ∀ r, z.testBit r = true → y.testBit r = true
      · obtain ⟨y, my, i, hi, rfl, sub⟩ := some
        obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp my
        have far' := List.pairwise_cons.mp ((List.pairwise_middle fun h => Far.symm h).mp far)
        have zl := subs_lt 15 t _ (List.getElem_mem hi)
        have zl' : (subs 15 t)[i] < 2^32 := Nat.lt_of_lt_of_le zl (by decide)
        obtain ⟨y1, y2, y3⟩ := hy y my
        have c := hx y i y1 y2 hi sub
        have r := ih _ _ (u ++ v) g1 (by
          intro y' m'
          obtain ⟨a1, a2, a3⟩ := hy y' (by rcases List.mem_append.mp m' with m | m <;> simp [m])
          refine ⟨a1, a2, ?_⟩
          intro j hj sub'
          have fr := far'.1 y' m'
          have ne : (subs 15 t)[j] ≠ (subs 15 t)[i] := by
            intro e
            obtain ⟨t', _, r1, r2, r3, r4, b1, b2, b3, d, e'⟩ := hits_four zl' self
            exact fr ⟨t', r1, r2, r3, r4, b1, b2, b3, d, ⟨sub _ e'.1, sub _ e'.2.1, sub _ e'.2.2.1, sub _ e'.2.2.2⟩,
              ⟨sub' _ (e ▸ e'.1), sub' _ (e ▸ e'.2.1), sub' _ (e ▸ e'.2.2.1), sub' _ (e ▸ e'.2.2.2)⟩⟩
          refine apart_mem ((List.mem_cons.mp (a3 j hj sub')).resolve_left ne) ?_
          apply Classical.byContradiction; intro ne'
          have lt : Nat.land (subs 15 t)[i] (subs 15 t)[j] < 2^32 := Nat.lt_of_le_of_lt Nat.and_le_left zl'
          obtain ⟨t', _, r1, r2, r3, r4, b1, b2, b3, d, e'⟩ := hits_four lt ne'
          have sp : ∀ r, (Nat.land (subs 15 t)[i] (subs 15 t)[j]).testBit r = true → (subs 15 t)[i].testBit r = true ∧ (subs 15 t)[j].testBit r = true := by
            intro r hr; have hr : ((subs 15 t)[i] &&& (subs 15 t)[j]).testBit r = true := hr; rw [Nat.testBit_and, Bool.and_eq_true] at hr; exact hr
          exact fr ⟨t', r1, r2, r3, r4, b1, b2, b3, d,
            ⟨sub _ (sp _ e'.1).1, sub _ (sp _ e'.2.1).1, sub _ (sp _ e'.2.2.1).1, sub _ (sp _ e'.2.2.2).1⟩,
            ⟨sub' _ (sp _ e'.1).2, sub' _ (sp _ e'.2.1).2, sub' _ (sp _ e'.2.2.1).2, sub' _ (sp _ e'.2.2.2).2⟩⟩) far'.2
        have r : ((u ++ v).map card).sum ≤ (u ++ v).length * (t - 1) + (k - ex (subs 15 t)[i]) := r
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.length_append, List.length_cons] at r ⊢
        have hm : (u.length + (v.length + 1)) * (t - 1) = (u.length + v.length) * (t - 1) + (t - 1) := by
          rw [← Nat.add_assoc, Nat.add_mul, Nat.one_mul]
        omega
      · refine ih l k ys g2 (fun y m => ?_) far
        obtain ⟨a1, a2, a3⟩ := hy y m
        refine ⟨a1, a2, fun i hi sub => ?_⟩
        refine (List.mem_cons.mp (a3 i hi sub)).resolve_left fun e => some ⟨y, m, i, hi, e, ?_⟩
        rw [← e]; exact sub
theorem pk_sound {t : Nat} {n : Nat → Nat} {A2 A3 : Nat} {gt Y test : Nat → Nat} {K : Nat → Bool} {c maxM : Nat}
    (ht : 1 ≤ t)
    (hn : ∀ r < 15, ∀ i (h : i < (subs 15 t).length), (n r).testBit (i+64) = (subs 15 t)[i].testBit r)
    (hW : ∀ t' r, (fld 32 A2 t').testBit r = true → r < 15)
    (hK : ∀ U (ys : List Nat), ys.length ≤ maxM → K U = true → (∀ y ∈ ys, y < 2^15 ∧ Clean A3 y ∧ Keeps t U y) → ys.Pairwise (Far A2) →
      (ys.map card).sum ≤ ys.length * (t - 1) + c) :
    ∀ j U (ys : List Nat), ys.length ≤ maxM → pk n (tag A2) gt Y test K j U = true → (∀ y ∈ ys, y < 2^15 ∧ Clean A3 y ∧ Keeps t U y) → ys.Pairwise (Far A2) →
      (ys.map card).sum ≤ ys.length * (t - 1) + (c + j) := by
  intro j
  induction j with
  | zero => intro U ys hlen h hy ap; exact hK U ys hlen h hy ap
  | succ j ih =>
    intro U ys hlen h hy ap
    have h : cond (Nat.blt U 18446744073709551616) true (force (Nat.sub U 18446744073709551616) fun p => force (Nat.land U p) fun U' =>
      force (Y (Nat.xor U p)) fun I => choose gt Y test (fun t' I => force (Nat.land (fld 32 (tag A2) (Nat.add t' 2)) I) fun V => force (low4 n V) fun g =>
        force (Nat.xor U (Nat.land U g)) (pk n (tag A2) gt Y test K j)) 12 U' I 0) = true := h
    cases z : Nat.blt U 18446744073709551616 with
    | true =>
      exact few (fun y m => card_le ht (hy y m).2.2 (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true z) (by decide))) _
    | false =>
      rw [z, Bool.cond_false] at h
      simp only [force_eq] at h
      obtain ⟨t', J, h⟩ := choose_some _ _ _ _ h
      simp only [fld_tag] at h
      have h : pk n (tag A2) gt Y test K j (U ^^^ (U &&& low4 n (Nat.land (fld 32 A2 t') J))) = true := h
      have pr : ∀ r, (Nat.land (fld 32 A2 t') J).testBit r = true → (fld 32 A2 t').testBit r = true := by
        intro r hr
        have hr : ((fld 32 A2 t') &&& J).testBit r = true := hr
        rw [Nat.testBit_and, Bool.and_eq_true] at hr; exact hr.1
      have lV : Nat.land (fld 32 A2 t') J < 2^15 := by
        refine Nat.lt_pow_two_of_testBit _ fun r hr => ?_
        cases e : (Nat.land (fld 32 A2 t') J).testBit r with
        | false => rfl
        | true => have := hW t' r (pr r e); omega
      have rows : low4 n (Nat.land (fld 32 A2 t') J) = 0 ∨ ∃ r1 r2 r3 r4 : Nat, r2 < r1 ∧ r3 < r2 ∧ r4 < r3 ∧
          ((fld 32 A2 t').testBit r1 = true ∧ (fld 32 A2 t').testBit r2 = true ∧ (fld 32 A2 t').testBit r3 = true ∧ (fld 32 A2 t').testBit r4 = true) ∧
          low4 n (Nat.land (fld 32 A2 t') J) = (((n r4 &&& n r3) &&& n r2) &&& n r1) := by
        generalize Nat.land (fld 32 A2 t') J = V at lV pr ⊢
        unfold low4
        rcases top_cases V 0 (fun r1 V => top V 0 fun r2 V => top V 0 fun r3 V => top V 0 fun r4 _ =>
            Nat.land (Nat.land (Nat.land (n r1) (n r2)) (n r3)) (n r4)) lV with q | ⟨r1, V1, q, l1, h1, g1⟩ <;> rw [q]
        · exact Or.inl rfl
        rcases top_cases V1 0 (fun r2 V => top V 0 fun r3 V => top V 0 fun r4 _ =>
            Nat.land (Nat.land (Nat.land (n r1) (n r2)) (n r3)) (n r4)) l1 with q | ⟨r2, V2, q, l2, h2, g2⟩ <;> rw [q]
        · exact Or.inl rfl
        rcases top_cases V2 0 (fun r3 V => top V 0 fun r4 _ =>
            Nat.land (Nat.land (Nat.land (n r1) (n r2)) (n r3)) (n r4)) l2 with q | ⟨r3, V3, q, l3, h3, g3⟩ <;> rw [q]
        · exact Or.inl rfl
        rcases top_cases V3 0 (fun r4 _ => Nat.land (Nat.land (Nat.land (n r1) (n r2)) (n r3)) (n r4)) l3 with q | ⟨r4, V4, q, _, h4, g4⟩ <;> rw [q]
        · exact Or.inl rfl
        have a2 := g1 _ h2; have b2 := g2 _ h3; have c2 := g3 _ h4
        exact Or.inr ⟨r4, r3, r2, r1, c2.1, b2.1, a2.1, ⟨pr _ (g1 _ (g2 _ c2.2).2).2, pr _ (g1 _ b2.2).2, pr _ a2.2, pr _ h1⟩, rfl⟩
      rcases rows with e | ⟨r1, r2, r3, r4, l1, l2, l3, hv, e⟩
      · rw [e, Nat.and_zero, Nat.xor_zero] at h
        have := ih U ys hlen h hy ap; omega
      rw [e] at h
      let has4 : Nat → Prop := fun y => y.testBit r1 = true ∧ y.testBit r2 = true ∧ y.testBit r3 = true ∧ y.testBit r4 = true
      have keep : ∀ y, Keeps t U y → ¬ has4 y → Keeps t (U ^^^ (U &&& (((n r4 &&& n r3) &&& n r2) &&& n r1))) y := by
        intro y hk no i hi sub
        have k := hk i hi sub
        have lt : ∀ r, (n r).testBit (i+64) = true → r < 15 → y.testBit r = true := by
          intro r hr lt; rw [hn r lt i hi] at hr; exact sub r hr
        have b := hW t' r1 hv.1
        have z : (((n r4 &&& n r3) &&& n r2) &&& n r1).testBit (i+64) = false := by
          cases q : (((n r4 &&& n r3) &&& n r2) &&& n r1).testBit (i+64) with
          | false => rfl
          | true =>
            simp only [Nat.testBit_and, Bool.and_eq_true] at q
            exact (no ⟨lt _ q.2 b, lt _ q.1.2 (by omega), lt _ q.1.1.2 (by omega), lt _ q.1.1.1 (by omega)⟩).elim
        rw [Nat.testBit_xor, Nat.testBit_and, k, z]; rfl
      by_cases some : ∃ y ∈ ys, has4 y
      · obtain ⟨y, my, hy4⟩ := some
        obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp my
        have ap' := List.pairwise_cons.mp ((List.pairwise_middle fun h => Far.symm h).mp ap)
        have oth : ∀ z ∈ u ++ v, ¬ has4 z := fun z hz h4 => ap'.1 z hz ⟨t', r1, r2, r3, r4, l1, l2, l3, hv, hy4, h4⟩
        have sb : ∀ s, (drop y r1).testBit s = true → y.testBit s = true := by
          intro s hs; rw [drop_bit hy4.1, Bool.and_eq_true] at hs; exact hs.1
        have yl := hy y my
        have dl : drop y r1 < 2^15 := by
          apply Nat.lt_pow_two_of_testBit; intro s hs
          cases e : (drop y r1).testBit s with
          | false => rfl
          | true => have := sb s e; rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le yl.1 (Nat.pow_le_pow_right (by omega) hs))] at this; simp at this
        have r := ih _ (u ++ drop y r1 :: v) (by simpa using hlen) h (by
            intro z hz
            rcases List.mem_append.mp hz with hz | hz
            · have m := hy z (by simp [hz]); exact ⟨m.1, m.2.1, keep z m.2.2 (oth z (by simp [hz]))⟩
            · rcases List.mem_cons.mp hz with rfl | hz
              · refine ⟨dl, ?_, keep _ (fun i hi sub => yl.2.2 i hi fun r hr => sb r (sub r hr)) ?_⟩
                · rintro ⟨t'', s1, s2, s3, s4, a, b, c, d, e⟩
                  exact yl.2.1 ⟨t'', s1, s2, s3, s4, a, b, c, d, sb _ e.1, sb _ e.2.1, sb _ e.2.2.1, sb _ e.2.2.2⟩
                · intro h4; have := h4.1; rw [drop_bit hy4.1] at this; simp at this
              · have m := hy z (by simp [hz]); exact ⟨m.1, m.2.1, keep z m.2.2 (oth z (by simp [hz]))⟩)
          ((List.pairwise_middle fun h => Far.symm h).mpr (List.pairwise_cons.mpr ⟨fun z hz => (ap'.1 z hz).mono sb fun _ h => h, ap'.2⟩))
        have c := card_drop hy4.1
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.length_append, List.length_cons] at r ⊢
        omega
      · have r := ih _ ys hlen h (fun z hz => ⟨(hy z hz).1, (hy z hz).2.1, keep z (hy z hz).2.2 fun h4 => some ⟨z, hz, h4⟩⟩) ap
        omega
theorem lowest : ∀ n b : Nat, n ^^^ (n-1) = 2^(b+1) - 1 → ∀ c < b, n.testBit c = false := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b h c hc
    have h0 := congrArg (· / 2) h
    have bit : ∀ x : Nat, x.testBit 0 = decide (x % 2 = 1) := fun x => Nat.testBit_zero x
    have even : n % 2 = 0 := by
      apply Classical.byContradiction; intro o
      have e : n / 2 = (n-1) / 2 := by omega
      have h1 : (n ^^^ (n-1)) / 2 = (2^(b+1) - 1) / 2 := h0
      rw [Nat.xor_div_two, e, Nat.xor_self] at h1
      have : 2^(b+1) = 2 * 2^b := by rw [Nat.pow_succ, Nat.mul_comm]
      have : 2^1 ≤ 2^b := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have ne : n ≠ 0 := by
      intro z; subst z
      have : 2^1 ≤ 2^(b+1) := Nat.pow_le_pow_right (by omega) (by omega)
      simp at h; omega
    cases c with
    | zero => rw [bit]; simp [even]
    | succ c =>
      have h1 : (n ^^^ (n-1)) / 2 = (2^(b+1) - 1) / 2 := h0
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b-1, by omega⟩
      rw [Nat.xor_div_two, show (n-1)/2 = n/2 - 1 by omega, show (2^(b'+1+1) - 1)/2 = 2^(b'+1) - 1 by
        have : 2^(b'+1+1) = 2 * 2^(b'+1) := by rw [Nat.pow_succ, Nat.mul_comm]
        omega] at h1
      rw [Nat.testBit_succ]; exact ih (n/2) (by omega) b' h1 c (by omega)
theorem borrow {U s H : Nat} (h : H ≠ 0) (e : U = s + 2^64 * H) : U - 2^64 = s + 2^64 * (H - 1) := by
  obtain ⟨G, rfl⟩ : ∃ G, H = G + 1 := ⟨H-1, by omega⟩
  rw [e, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]; omega
theorem xor_high {s H G : Nat} (lo : s < 2^64) : (s + 2^64 * H) ^^^ (s + 2^64 * G) = 2^64 * (H ^^^ G) := by
  apply Nat.eq_of_testBit_eq; intro c
  rw [Nat.testBit_xor, split_bit lo, split_bit lo, Nat.testBit_two_pow_mul, Nat.testBit_xor]
  by_cases l : c < 64
  · rw [ite_eq_left l, ite_eq_left l]; simp; omega
  · rw [ite_eq_right l, ite_eq_right l]; simp; intro; omega
theorem high_eq (b : Nat) : 2^64 * (2^(b+1) - 1) = 2^(b+65) - 2^64 := by
  have : 2^(b+65) = 2^64 * 2^(b+1) := by rw [← Nat.pow_add]; congr 1; omega
  rw [this, Nat.mul_sub, Nat.mul_one]
theorem mem_sound {t : Nat} {Y : Nat → Nat} {K : List Nat → Bool} (hY : ∀ i (h : i < (subs 15 t).length), Y (2^(i+65) - 2^64) = (subs 15 t)[i])
    {P : Prop} {ys : List Nat} (hK : ∀ l, K l = true → (∀ y ∈ ys, Cover t l y) → P) :
    ∀ f U l, mem Y K f U l = true → (∀ y ∈ ys, ∀ i (h : i < (subs 15 t).length), (∀ r, (subs 15 t)[i].testBit r = true → y.testBit r = true) →
      U.testBit (i+64) = true ∨ (subs 15 t)[i] ∈ l) → P := by
  intro f
  induction f with
  | zero => intro U l h; simp [mem] at h
  | succ f ih =>
    intro U l h hy
    have h : cond (Nat.blt U 18446744073709551616) (K l) (force (Nat.sub U 18446744073709551616) fun p => force (Y (Nat.xor U p)) fun y =>
      force (Nat.land U p) fun U => mem Y K f U (List.cons y l)) = true := h
    have T : (18446744073709551616 : Nat) = 2^64 := by decide
    cases z : Nat.blt U 18446744073709551616 with
    | true =>
      rw [z, Bool.cond_true] at h
      refine hK l h fun y m i hi sub => (hy y m i hi sub).resolve_left ?_
      have z : U < 2^64 := by rw [← T]; exact Nat.le_of_ble_eq_true z
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le z (Nat.pow_le_pow_right (by omega) (by omega)))]; simp
    | false =>
      rw [z, Bool.cond_false] at h
      simp only [force_eq] at h
      have ge : 2^64 ≤ U := by
        apply Nat.le_of_not_lt; intro lt; rw [← T] at lt
        rw [show Nat.blt U 18446744073709551616 = true from Nat.ble_eq_true_of_le lt] at z; simp at z
      have lo := Nat.mod_lt U (Nat.pow_pos (n := 64) (by omega : 0 < 2))
      have hi0 : U / 2^64 ≠ 0 := by
        have := Nat.div_pos ge (Nat.pow_pos (n := 64) (by omega : 0 < 2)); omega
      have spl : U = U % 2^64 + 2^64 * (U / 2^64) := by have := Nat.mod_add_div U (2^64); omega
      generalize hH : U / 2^64 = H at hi0 spl
      generalize hs : U % 2^64 = s at lo spl
      obtain ⟨b, b1, b2, b3⟩ := low_bit H hi0
      have b2 : H ^^^ (H - 1) = 2^(b+1) - 1 := b2
      have sub1 : U - 2^64 = s + 2^64 * (H - 1) := borrow hi0 spl
      have x1 : Nat.xor U (Nat.sub U 18446744073709551616) = 2^(b+65) - 2^64 := by
        show U ^^^ (U - 18446744073709551616) = _
        have sub2 : s + 2^64 * H - 2^64 = s + 2^64 * (H - 1) := borrow hi0 rfl
        rw [T, spl, sub2, xor_high lo, b2, high_eq]
      have x2 : ∀ c, 64 ≤ c → c ≠ b+64 → U.testBit c = true → (Nat.land U (Nat.sub U 18446744073709551616)).testBit c = true := by
        intro c c1 c2 c3
        show (U &&& (U - 18446744073709551616)).testBit c = true
        have hb : H.testBit (c-64) = true := by rw [spl, split_bit lo, ite_eq_right (by omega)] at c3; exact c3
        rw [Nat.testBit_and, c3, T, sub1, split_bit lo, ite_eq_right (by omega)]
        have := congrArg (fun x => Nat.testBit x (c-64)) b2
        have lt : b < c-64 ∨ c-64 < b := by omega
        rcases lt with lt | lt
        · simp only [Nat.testBit_xor, hb, Nat.testBit_two_pow_sub_one] at this
          rw [show decide (c-64 < b+1) = false by simp; omega] at this
          cases q : (H-1).testBit (c-64) <;> simp [q] at this ⊢
        · rw [lowest H b b2 _ lt] at hb; simp at hb
      rw [x1] at h
      refine ih _ _ h fun y m i hi sub => ?_
      rcases hy y m i hi sub with c | c
      · by_cases e : i = b
        · subst e; rw [hY i hi]; exact Or.inr (by simp)
        · exact Or.inl (x2 _ (by omega) (by omega) c)
      · exact Or.inr (List.mem_cons_of_mem _ c)
noncomputable def expHi (q3 V z0 : Nat) : Nat → Nat → Bool → List Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → Bool → List Nat → List Nat) (fun z added acc => cond added (List.cons z acc) acc)
    (fun r ih z added acc =>
      cond (Nat.ble (Nat.pow 2 r) z0) (cond added (List.cons z acc) acc)
        (force (Nat.add z (Nat.pow 2 r)) fun z' =>
          isZero (hits q3 V z') (ih z' true (ih z added acc)) (ih z added acc)))
noncomputable def expandHi (q3 V : Nat) (l : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) List.nil (fun z _ acc => expHi q3 V z 15 z false acc) l
noncomputable def filterChosen (q2 W2 : Nat) (gt : Nat → Nat) (chosen lo : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) lo (fun c _ acc =>
    List.rec (motive := fun _ => List Nat) List.nil (fun _ _ _ => fastApart q2 W2 gt c 1200 acc) acc) chosen
noncomputable def cq1 (q2 W2 : Nat) : Nat → List Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => List Nat → Nat → Bool) (fun _ _ => false)
    (fun _ ih l k => List.rec (motive := fun _ => Bool) true (fun y rest _ =>
      isZero k false (cond (isZero (hits q2 W2 y) false true)
        (cond (ih (apart q2 W2 y rest) (Nat.sub k 1)) (ih rest k) false) false)) l)
noncomputable def cqHiLo (q2 W2 : Nat) (gt : Nat → Nat) : Nat → List Nat → List Nat → List Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => List Nat → List Nat → List Nat → Nat → Nat → Bool) (fun _ _ _ _ _ => false)
    (fun _ ih hi lo chosen k m => isZero m true (List.rec (motive := fun _ => Bool)
      (cond (Nat.ble m k) true (cq1 q2 W2 1200 (filterChosen q2 W2 gt chosen lo) k))
      (fun y rest _ => force (Nat.sub (bits 15 y) 9) fun w =>
        cond (Nat.ble w k) (cond (isZero (hits q2 W2 y) false true)
          (cond (force (Nat.sub k w) fun k' => ih (fastApart q2 W2 gt y 1200 rest) lo (List.cons y chosen) k' (Nat.sub m 1))
            (ih rest lo chosen k m) false) false) false) hi))
theorem expHi_mono {q3 V z0 : Nat} : ∀ n z added acc a, a ∈ acc → a ∈ expHi q3 V z0 n z added acc := by
  intro n; induction n with
  | zero => intro z added acc a h; cases added <;> simp [expHi, h]
  | succ r ih =>
    intro z added acc a h
    change a ∈ cond (Nat.ble (Nat.pow 2 r) z0) (cond added (List.cons z acc) acc)
      (force (Nat.add z (Nat.pow 2 r)) fun z' =>
        isZero (hits q3 V z') (expHi q3 V z0 r z' true (expHi q3 V z0 r z added acc)) (expHi q3 V z0 r z added acc))
    cases Nat.ble (Nat.pow 2 r) z0 with
    | true => cases added <;> simp [h]
    | false =>
      simp only [Bool.cond_false, force_eq]
      have h1 := ih z added acc a h
      rw [isZero_eq]; split
      · exact ih _ true _ a h1
      · exact h1
theorem expHi_mem {q3 A3 y z0 : Nat} (hy : y < 2^15) (cl : Clean A3 y)
    (hlow : ∀ r < 15, 2^r ≤ z0 → y.testBit r = z0.testBit r) :
    ∀ n, n ≤ 15 → ∀ z added acc, z < 2^15 →
      (∀ r, z.testBit r = true → y.testBit r = true) →
      (∀ r, n ≤ r → r < 15 → y.testBit r = true → z.testBit r = true) →
      (∀ r < 15, 2^r ≤ z0 → z.testBit r = z0.testBit r) →
      (∀ r < n, z0 < 2^r → z.testBit r = false) →
      (added = true ∨ ∃ r < n, y.testBit r = true ∧ z0 < 2^r) →
      y ∈ expHi q3 (tag A3) z0 n z added acc := by
  have eq_of_all : ∀ n z, z < 2^15 → (∀ r, z.testBit r = true → y.testBit r = true) →
      (∀ r, n ≤ r → r < 15 → y.testBit r = true → z.testBit r = true) →
      (∀ r < 15, 2^r ≤ z0 → z.testBit r = z0.testBit r) →
      (∀ r < n, 2^r ≤ z0) → y = z := by
    intro n z hz sub eqh eqlow hall
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 15
    · by_cases rn : r < n
      · rw [hlow r hr (hall r rn), eqlow r hr (hall r rn)]
      · cases ey : y.testBit r with
        | true => exact (eqh r (by omega) hr ey).symm
        | false => cases ez : z.testBit r with
          | false => rfl
          | true => have := sub r ez; rw [ey] at this; simp at this
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega) (by omega)))]
  intro n; induction n with
  | zero =>
    intro _ z added acc hz sub eqh eqlow _ hadd
    have ha : added = true := by rcases hadd with h | ⟨r, hr, _⟩; exact h; omega
    subst ha
    have eyz : y = z := eq_of_all 0 z hz sub eqh eqlow (fun r hr => by omega)
    subst eyz; simp [expHi]
  | succ r ih =>
    intro hr z added acc hz sub eqh eqlow hzero hadd
    change y ∈ cond (Nat.ble (2^r) z0) (cond added (List.cons z acc) acc)
      (force (z + 2^r) fun z' =>
        isZero (hits q3 (tag A3) z') (expHi q3 (tag A3) z0 r z' true (expHi q3 (tag A3) z0 r z added acc)) (expHi q3 (tag A3) z0 r z added acc))
    cases hle : Nat.ble (2^r) z0 with
    | true =>
      rw [Bool.cond_true]
      have h2r : 2^r ≤ z0 := Nat.le_of_ble_eq_true hle
      have hall : ∀ s < r + 1, 2^s ≤ z0 := fun s hs => Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) h2r
      have ha : added = true := by
        rcases hadd with h | ⟨s, hs, _, hgt⟩
        · exact h
        · have := hall s hs; omega
      subst ha
      have eyz : y = z := eq_of_all (r + 1) z hz sub eqh eqlow hall
      subst eyz; simp
    | false =>
      rw [Bool.cond_false, force_eq]
      have hgt : z0 < 2^r := Nat.lt_of_not_ge (Nat.not_le_of_not_ble_eq_true (by rw [hle]; simp))
      have ez : z.testBit r = false := hzero r (by omega) hgt
      cases ey : y.testBit r with
      | false =>
        have h1 := ih (by omega) z added acc hz sub (fun s hs1 hs2 hys => by
          by_cases es : s = r
          · subst es; rw [ey] at hys; simp at hys
          · exact eqh s (by omega) hs2 hys) eqlow (fun s hs hg => hzero s (by omega) hg) (by
            rcases hadd with h | ⟨s, hs, hys, hgs⟩
            · exact Or.inl h
            · right; refine ⟨s, ?_, hys, hgs⟩
              have : s ≠ r := by intro e; subst e; rw [ey] at hys; simp at hys
              omega)
        rw [isZero_eq]; split
        · exact expHi_mono r _ true _ y h1
        · exact h1
      | true =>
        have h0 := clean_hits (q3 := q3) cl hz (by omega) ez ey sub
        rw [h0, isZero_eq, ite_eq_left rfl]
        have lt15 : z + 2^r < 2^15 := by
          have h : (z ||| 2^r) < 2^15 := Nat.or_lt_two_pow hz (Nat.pow_lt_pow_right (by omega) (by omega))
          have e : z + 2^r = z ||| 2^r := by
            apply Nat.eq_of_testBit_eq; intro s
            by_cases rs : s = r
            · subst rs; rw [Nat.testBit_or, Nat.testBit_two_pow_self, Nat.add_comm, Nat.testBit_two_pow_add_eq, ez]; rfl
            · rw [add_bit ez rs, Nat.testBit_or, Nat.testBit_two_pow_of_ne (Ne.symm rs), Bool.or_false]
          rw [e]; exact h
        exact ih (by omega) (z + 2^r) true _ lt15 (fun s hs => by
          by_cases rs : s = r
          · subst rs; exact ey
          · rw [add_bit ez rs] at hs; exact sub s hs)
          (fun s hs1 hs2 hys => by
            by_cases rs : s = r
            · subst rs; rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, ez]; rfl
            · rw [add_bit ez rs]; exact eqh s (by omega) hs2 hys)
          (fun s hs hle' => by
            have rs : s ≠ r := by intro e; subst e; omega
            rw [add_bit ez rs]; exact eqlow s hs hle')
          (fun s hs hg => by
            rw [add_bit ez (by omega)]; exact hzero s (by omega) hg)
          (Or.inl rfl)
theorem expandHi_mem {q3 A3 y : Nat} (hy : y < 2^15) (cl : Clean A3 y) {z : Nat} {l : List Nat}
    (hz : z < 2^15) (hm : z ∈ l) (sub : ∀ r, z.testBit r = true → y.testBit r = true)
    (hlow : ∀ r < 15, 2^r ≤ z → y.testBit r = z.testBit r)
    (strict : ∃ r < 15, y.testBit r = true ∧ z < 2^r) :
    y ∈ expandHi q3 (tag A3) l := by
  induction l with
  | nil => simp at hm
  | cons x l ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact expHi_mem hy cl hlow 15 (Nat.le_refl _) z false _ hz sub (fun r h1 h2 => by omega)
        (fun r _ _ => rfl) (fun r _ hg => Nat.testBit_lt_two_pow hg) (Or.inr strict)
    · exact expHi_mono 15 x false _ y (ih hm)
theorem mem_subs : ∀ n t x, x < 2^n → ((List.range n).filter fun r => x.testBit r).length = t → x ∈ subs n t := by
  intro n; induction n with
  | zero =>
    intro t x hx hc
    have x0 : x = 0 := by omega
    subst x0; simp at hc; subst hc; simp [subs]
  | succ n ih =>
    intro t x hx hc
    rw [List.range_succ, List.filter_append, List.length_append] at hc
    cases e : x.testBit n with
    | false =>
      have ltn : x < 2^n := by
        apply Nat.lt_of_not_ge; intro ge
        have lo : x - 2^n < 2^n := by rw [Nat.pow_succ] at hx; omega
        have sp : x = 2^n + (x - 2^n) := by omega
        have : x.testBit n = true := by rw [sp, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow lo]; rfl
        rw [e] at this; simp at this
      simp [e] at hc
      cases t with
      | zero =>
        have x0 : x = 0 := by
          apply Nat.eq_of_testBit_eq; intro r
          by_cases hr : r < n
          · cases er : x.testBit r with
            | false => simp
            | true =>
              have := List.mem_filter.mpr ⟨List.mem_range.mpr hr, er⟩
              rw [List.length_eq_zero_iff.mp hc] at this; simp at this
          · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ltn (Nat.pow_le_pow_right (by omega) (by omega)))]; simp
        subst x0; simp [subs]
      | succ t => exact List.mem_append_left _ (ih (t + 1) x ltn hc)
    | true =>
      simp [e] at hc
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have ge : 2^n ≤ x := Nat.ge_two_pow_of_testBit e
      have lo : x - 2^n < 2^n := by rw [Nat.pow_succ] at hx; omega
      have sp : x = 2^n + (x - 2^n) := by omega
      have same : ((List.range n).filter fun r => (x - 2^n).testBit r) = (List.range n).filter fun r => x.testBit r := by
        apply List.filter_congr; intro r hr
        have := List.mem_range.mp hr
        conv => rhs; rw [sp, Nat.testBit_two_pow_add_gt this]
      have hmem := ih t' (x - 2^n) lo (by rw [same]; omega)
      exact List.mem_append_right _ (List.mem_map.mpr ⟨x - 2^n, hmem, sp.symm⟩)
theorem subs_cover_low : ∀ n t y, y < 2^n → t ≤ ((List.range n).filter fun r => y.testBit r).length →
    ∃ z ∈ subs n t, (∀ r, z.testBit r = true → r < n ∧ y.testBit r = true) ∧
      (∀ r < n, 2^r ≤ z → y.testBit r = true → z.testBit r = true) := by
  intro n; induction n with
  | zero =>
    intro t y hy hc
    have ht : t = 0 := by simp at hc; omega
    subst ht; exact ⟨0, by simp [subs], fun r hr => by simp at hr, fun r hr => by omega⟩
  | succ n ih =>
    intro t y hy hc
    cases t with
    | zero => exact ⟨0, by simp [subs], fun r hr => by simp at hr, fun r _ hle => by have := Nat.pow_pos (n := r) (by omega : 0 < 2); omega⟩
    | succ t =>
      rw [List.range_succ, List.filter_append, List.length_append] at hc
      by_cases hlow : t + 1 ≤ ((List.range n).filter fun r => y.testBit r).length
      · have lo : y % 2^n < 2^n := Nat.mod_lt y (Nat.pow_pos (n := n) (by omega : 0 < 2))
        have same : ((List.range n).filter fun r => (y % 2^n).testBit r) = (List.range n).filter fun r => y.testBit r := by
          apply List.filter_congr; intro r hr; rw [Nat.testBit_mod_two_pow, decide_eq_true (List.mem_range.mp hr), Bool.true_and]
        obtain ⟨z, hz, hsub, hlo⟩ := ih (t + 1) (y % 2^n) lo (by rw [same]; exact hlow)
        have lzn : z < 2^n := subs_lt n (t + 1) z hz
        refine ⟨z, List.mem_append_left _ hz, fun r hr => ?_, fun r hr h2r hyr => ?_⟩
        · obtain ⟨rn, hy'⟩ := hsub r hr
          rw [Nat.testBit_mod_two_pow, decide_eq_true rn, Bool.true_and] at hy'
          exact ⟨by omega, hy'⟩
        · have rn : r < n := by
            apply Classical.byContradiction; intro ge
            have : 2^n ≤ 2^r := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          exact hlo r rn h2r (by rw [Nat.testBit_mod_two_pow, decide_eq_true rn, Bool.true_and]; exact hyr)
      · have ey : y.testBit n = true := by
          cases e : y.testBit n with
          | true => rfl
          | false => simp [e] at hc; omega
        simp [ey] at hc
        have eqc : ((List.range (n + 1)).filter fun r => y.testBit r).length = t + 1 := by
          rw [List.range_succ, List.filter_append, List.length_append]; simp [ey]; omega
        exact ⟨y, mem_subs (n + 1) (t + 1) y hy eqc, fun r hr => ⟨by
          apply Classical.byContradiction; intro ge
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))] at hr; simp at hr, hr⟩,
          fun _ _ _ hyr => hyr⟩
theorem bits_eq_card (n y : Nat) : bits n y = ((List.range n).filter fun r => y.testBit r).length := by
  induction n generalizing y with
  | zero => simp [bits]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
    have h0 : y.testBit 0 = decide (y % 2 = 1) := Nat.testBit_zero y
    have hs : ((fun r => y.testBit r) ∘ Nat.succ) = fun r => (y / 2).testBit r := by
      funext r; exact Nat.testBit_succ y r
    rw [hs]
    have h1 := ih (y / 2)
    unfold bits
    cases e : y.testBit 0 with
    | true => rw [e] at h0; have hm : y % 2 = 1 := of_decide_eq_true h0.symm; simp [List.length_map]; omega
    | false => rw [e] at h0; have hm : y % 2 ≠ 1 := of_decide_eq_false h0.symm; simp [List.length_map]; omega
theorem filterChosen_mem {q2 A2 : Nat} {gt : Nat → Nat} {chosen lo : List Nat} {s : Nat}
    (hc : ∀ c ∈ chosen, c < 2^15 ∧ Far A2 c s) (hs : s ∈ lo) : s ∈ filterChosen q2 (tag A2) gt chosen lo := by
  induction chosen with
  | nil => exact hs
  | cons c chosen ih =>
    have h1 := ih (fun c' m => hc c' (List.mem_cons_of_mem _ m))
    have hc0 := hc c (by simp)
    change s ∈ List.rec (motive := fun _ => List Nat) List.nil
      (fun _ _ _ => fastApart q2 (tag A2) gt c 1200 (filterChosen q2 (tag A2) gt chosen lo)) (filterChosen q2 (tag A2) gt chosen lo)
    cases e : filterChosen q2 (tag A2) gt chosen lo with
    | nil => rw [e] at h1; simp at h1
    | cons a l => rw [e] at h1; exact fastApart_mem hc0.1 hc0.2 1200 (a :: l) h1
theorem cq1_sound {q2 A2 : Nat} : ∀ f l k (ys : List Nat), cq1 q2 (tag A2) f l k = true →
    (∀ y ∈ ys, y < 2^15 ∧ (card y ≤ 9 ∨ (card y ≤ 10 ∧ y ∈ l))) → ys.Pairwise (Far A2) → (ys.map card).sum ≤ ys.length * 9 + k := by
  intro f; induction f with
  | zero => intro l k ys h; simp [cq1] at h
  | succ f ih =>
    intro l k ys h hy far
    cases l with
    | nil => exact few (fun y m => (hy y m).2.resolve_right (by simp)) k
    | cons y0 rest =>
      have h : isZero k false (cond (isZero (hits q2 (tag A2) y0) false true)
        (cond (cq1 q2 (tag A2) f (apart q2 (tag A2) y0 rest) (Nat.sub k 1)) (cq1 q2 (tag A2) f rest k) false) false) = true := h
      rw [isZero_eq] at h; split at h
      · simp at h
      · rename_i hk0
        obtain ⟨w2, h⟩ := cond_and h
        obtain ⟨g1, g2⟩ := cond_and h
        have self : hits q2 (tag A2) y0 ≠ 0 := by intro e; rw [isZero_eq, ite_eq_left e] at w2; simp at w2
        by_cases some : y0 ∈ ys
        · obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp some
          have far' := List.pairwise_cons.mp ((List.pairwise_middle fun h => Far.symm h).mp far)
          have yl0 := (hy y0 (by simp)).1
          have yl0' : y0 < 2^32 := Nat.lt_of_lt_of_le yl0 (by decide)
          have cy0 : card y0 ≤ 10 := by rcases (hy y0 (by simp)).2 with h9 | ⟨h10, _⟩; omega; exact h10
          have r : ((u ++ v).map card).sum ≤ (u ++ v).length * 9 + (k - 1) := ih _ _ (u ++ v) g1 (by
            intro y' m'
            obtain ⟨a1, a2⟩ := hy y' (by rcases List.mem_append.mp m' with m | m <;> simp [m])
            refine ⟨a1, ?_⟩
            rcases a2 with small | ⟨c10, mem⟩
            · exact Or.inl small
            · right; refine ⟨c10, ?_⟩
              have fr := far'.1 y' m'
              have ne : y' ≠ y0 := by
                intro e; subst e
                obtain ⟨t', _, r1, r2, r3, r4, b1, b2, b3, d, e'⟩ := hits_four yl0' self
                exact fr ⟨t', r1, r2, r3, r4, b1, b2, b3, d, e', e'⟩
              refine apart_mem ((List.mem_cons.mp mem).resolve_left ne) ?_
              apply Classical.byContradiction; intro ne'
              have lt : Nat.land y0 y' < 2^32 := Nat.lt_of_le_of_lt Nat.and_le_left yl0'
              obtain ⟨t', _, r1, r2, r3, r4, b1, b2, b3, d, e'⟩ := hits_four lt ne'
              have sp : ∀ r, (Nat.land y0 y').testBit r = true → y0.testBit r = true ∧ y'.testBit r = true := by
                intro r hr; have hr : (y0 &&& y').testBit r = true := hr; rw [Nat.testBit_and, Bool.and_eq_true] at hr; exact hr
              exact fr ⟨t', r1, r2, r3, r4, b1, b2, b3, d,
                ⟨(sp _ e'.1).1, (sp _ e'.2.1).1, (sp _ e'.2.2.1).1, (sp _ e'.2.2.2).1⟩,
                ⟨(sp _ e'.1).2, (sp _ e'.2.1).2, (sp _ e'.2.2.1).2, (sp _ e'.2.2.2).2⟩⟩) far'.2
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.length_append, List.length_cons] at r ⊢
          omega
        · exact ih rest k ys g2 (fun y m => ⟨(hy y m).1, (hy y m).2.imp id fun ⟨c10, h⟩ =>
            ⟨c10, (List.mem_cons.mp h).resolve_left (fun e => by subst e; exact some m)⟩⟩) far
theorem cqHiLo_sound {q2 A2 : Nat} {gt : Nat → Nat} : ∀ f hi lo chosen k m (ys : List Nat),
    cqHiLo q2 (tag A2) gt f hi lo chosen k m = true → ys.length ≤ m →
    (∀ c ∈ chosen, c < 2^15) →
    (∀ y ∈ ys, y < 2^15 ∧ (card y ≤ 9 ∨ y ∈ hi ∨ (card y ≤ 10 ∧ y ∈ lo)) ∧ ∀ c ∈ chosen, Far A2 c y) →
    ys.Pairwise (Far A2) → (ys.map card).sum ≤ ys.length * 9 + k := by
  intro f; induction f with
  | zero => intro hi lo chosen k m ys h; simp [cqHiLo] at h
  | succ f ih =>
    intro hi lo chosen k m ys h hlen hch hy far
    have h : isZero m true (List.rec (motive := fun _ => Bool)
      (cond (Nat.ble m k) true (cq1 q2 (tag A2) 1200 (filterChosen q2 (tag A2) gt chosen lo) k))
      (fun y rest _ => force (Nat.sub (bits 15 y) 9) fun w =>
        cond (Nat.ble w k) (cond (isZero (hits q2 (tag A2) y) false true)
          (cond (force (Nat.sub k w) fun k' => cqHiLo q2 (tag A2) gt f (fastApart q2 (tag A2) gt y 1200 rest) lo (List.cons y chosen) k' (Nat.sub m 1))
            (cqHiLo q2 (tag A2) gt f rest lo chosen k m) false) false) false) hi) = true := h
    rw [isZero_eq] at h; split at h
    · rename_i hm0; subst hm0
      cases ys with
      | nil => simp
      | cons _ _ => simp at hlen
    · cases hi with
      | nil =>
        change cond (Nat.ble m k) true (cq1 q2 (tag A2) 1200 (filterChosen q2 (tag A2) gt chosen lo) k) = true at h
        cases hmk : Nat.ble m k with
        | true =>
          have le : m ≤ k := Nat.le_of_ble_eq_true hmk
          have c10 : ∀ y ∈ ys, card y ≤ 10 := by
            intro y my; rcases (hy y my).2.1 with h9 | hhi | ⟨h10, _⟩
            · omega
            · simp at hhi
            · exact h10
          have := few c10 0; omega
        | false =>
          rw [hmk, Bool.cond_false] at h
          refine cq1_sound 1200 _ k ys h (fun y my => ?_) far
          obtain ⟨h1, h2, h3⟩ := hy y my
          refine ⟨h1, ?_⟩
          rcases h2 with h9 | hhi | ⟨h10, hlo⟩
          · exact Or.inl h9
          · simp at hhi
          · exact Or.inr ⟨h10, filterChosen_mem (fun c hc => ⟨hch c hc, h3 c hc⟩) hlo⟩
      | cons y0 rest =>
        change force (Nat.sub (bits 15 y0) 9) (fun w => cond (Nat.ble w k) (cond (isZero (hits q2 (tag A2) y0) false true)
          (cond (force (Nat.sub k w) fun k' => cqHiLo q2 (tag A2) gt f (fastApart q2 (tag A2) gt y0 1200 rest) lo (List.cons y0 chosen) k' (Nat.sub m 1))
            (cqHiLo q2 (tag A2) gt f rest lo chosen k m) false) false) false) = true at h
        simp only [force_eq] at h
        obtain ⟨hw, h⟩ := cond_and h
        obtain ⟨w2, h⟩ := cond_and h
        obtain ⟨g1, g2⟩ := cond_and h
        have hw := Nat.le_of_ble_eq_true hw
        have self : hits q2 (tag A2) y0 ≠ 0 := by intro e; rw [isZero_eq, ite_eq_left e] at w2; simp at w2
        by_cases some : y0 ∈ ys
        · obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp some
          have far' := List.pairwise_cons.mp ((List.pairwise_middle fun h => Far.symm h).mp far)
          have yl0 := (hy y0 (by simp)).1
          have yl0' : y0 < 2^32 := Nat.lt_of_lt_of_le yl0 (by decide)
          have len' : (u ++ v).length ≤ m - 1 := by simp at hlen ⊢; omega
          have r : ((u ++ v).map card).sum ≤ (u ++ v).length * 9 + (k - (bits 15 y0 - 9)) :=
            ih _ lo (y0 :: chosen) _ (m - 1) (u ++ v) g1 len' (fun c hc => by
              rcases List.mem_cons.mp hc with rfl | hc; exact yl0; exact hch c hc) (by
              intro y' m'
              obtain ⟨a1, a2, a3⟩ := hy y' (by rcases List.mem_append.mp m' with m | m <;> simp [m])
              have fr := far'.1 y' m'
              refine ⟨a1, ?_, fun c hc => by rcases List.mem_cons.mp hc with rfl | hc; exact fr; exact a3 c hc⟩
              rcases a2 with h9 | hhi | hlo
              · exact Or.inl h9
              · right; left
                have ne : y' ≠ y0 := by
                  intro e; subst e
                  obtain ⟨t', _, r1, r2, r3, r4, b1, b2, b3, d, e'⟩ := hits_four yl0' self
                  exact fr ⟨t', r1, r2, r3, r4, b1, b2, b3, d, e', e'⟩
                exact fastApart_mem yl0 fr 1200 rest ((List.mem_cons.mp hhi).resolve_left ne)
              · exact Or.inr (Or.inr hlo)) far'.2
          have cb : bits 15 y0 = card y0 := bits_eq_card 15 y0
          have hw' : bits 15 y0 - 9 ≤ k := hw
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.length_append, List.length_cons] at r ⊢
          omega
        · refine ih rest lo chosen k m ys g2 hlen hch (fun y my => ?_) far
          obtain ⟨a1, a2, a3⟩ := hy y my
          refine ⟨a1, ?_, a3⟩
          rcases a2 with h9 | hhi | hlo
          · exact Or.inl h9
          · exact Or.inr (Or.inl ((List.mem_cons.mp hhi).resolve_left fun e => by subst e; exact some my))
          · exact Or.inr (Or.inr hlo)
end Karp
end LeapsInBounds.Proofs.Zarankiewicz16
