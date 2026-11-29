module

public import LeapsInBounds.Statements.CircleInSquare

/-!
# Lower bound for packing 12 unit circles in a square

Proves `s(12) ≥ 2 + 15√34 / 17` (`RadicalLowerBound 12 [(34, 1), (15, 34)] 17`).
Rescaling a strictly smaller packing of 12 unit circles into `[0, 15]²` gives
pairwise squared distances strictly greater than `34`. Pigeonhole excludes any
six points in a width-5 row or column; remaining configurations classify on the
`3 × 3` coarse grid (splitting cells with 2 points along diagonals) into 250
`D₄`-canonical cases, each refuted by a compact kernel-checked certificate
combining Newton distance tightening and a 5-round exact integer secant-dual
contradiction on an `ℓ∞` neighborhood of radius `1/4` around the optimal lattice.
-/

open LeapsInBounds.CircleInSquare

/-! ## 1. Rescaling Primitives and Width-5 Strip Exclusion -/

private lemma add_mem_closedBall (p : Plane) {u v : ℝ} (h : u ^ 2 + v ^ 2 ≤ 1) :
    p + !₂[u, v] ∈ Metric.closedBall p 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq]
  simpa [Fin.sum_univ_two] using h

private lemma center_bounds {s : ℝ} {p : Plane} (h : Metric.closedBall p 1 ⊆ square s) :
    1 ≤ p 0 ∧ p 0 ≤ s - 1 ∧ 1 ≤ p 1 ∧ p 1 ≤ s - 1 := by
  have h1 := h (add_mem_closedBall p (u := -1) (v := 0) (by norm_num))
  have h2 := h (add_mem_closedBall p (u := 1) (v := 0) (by norm_num))
  have h3 := h (add_mem_closedBall p (u := 0) (v := -1) (by norm_num))
  have h4 := h (add_mem_closedBall p (u := 0) (v := 1) (by norm_num))
  simp only [square, Set.mem_ofPred_eq, PiLp.add_apply] at h1 h2 h3 h4
  simp at h1 h2 h3 h4
  refine ⟨by linarith [h1.1], by linarith [h2.2.1], by linarith [h3.2.2.1], by linarith [h4.2.2.2]⟩

private lemma four_le_dist_sq {n : ℕ} {s : ℝ} {c : Fin n → Plane} (h : IsPacking s c)
    {i j : Fin n} (hij : i ≠ j) :
    4 ≤ (c i 0 - c j 0) ^ 2 + (c i 1 - c j 1) ^ 2 := by
  have h2 := (disjoint_ball_ball_iff one_pos one_pos).1 (h.2.2 i j hij)
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at h2
  nlinarith [Real.sq_sqrt (show 0 ≤ (c i 0 - c j 0) ^ 2 + (c i 1 - c j 1) ^ 2 by positivity)]

private def node (i : Fin 12) : ℤ × ℤ :=
  let k : ℤ := i.val
  (5 * (2 * (k % 2) + (k / 2) % 2), 3 * (k / 2))

private lemma sq_span {a b lo w : ℝ} (ha : lo ≤ a ∧ a ≤ lo + w)
    (hb : lo ≤ b ∧ b ≤ lo + w) : (a - b) ^ 2 ≤ w ^ 2 := by
  nlinarith only [mul_nonneg (show 0 ≤ w - (a - b) by linarith)
    (show 0 ≤ w + (a - b) by linarith)]

private lemma cover {s x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n)
    (ht : x ≤ n * s) : ∃ k : Fin n, (k.val : ℝ) * s ≤ x ∧ x ≤ (k.val + 1 : ℝ) * s := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : (n : ℝ) * s ≤ x
    · exact ⟨⟨n, by omega⟩, h, by simpa using ht⟩
    · have hn' : 0 < n := by
        by_contra! hle
        have hz : n = 0 := by omega
        subst n
        simp_all
      obtain ⟨k, hl, hu⟩ := ih hn' (le_of_lt (lt_of_not_ge h))
      exact ⟨k.castSucc, hl, hu⟩

private theorem six_in_strip_false {x y : Fin 12 → ℝ} {S : Finset (Fin 12)}
    (hcard : S.card = 6) {a : ℝ}
    (hx : ∀ i ∈ S, a ≤ x i ∧ x i ≤ a + 5)
    (hy : ∀ i ∈ S, 0 ≤ y i ∧ y i ≤ 15)
    (hp : ∀ i j : Fin 12, i ≠ j → 34 < (x j - x i) ^ 2 + (y j - y i) ^ 2) : False := by
  classical
  let e : Fin 6 ≃ S := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  have hit : ∀ t : Fin 6, ∃ k : Fin 5, (k.val : ℝ) * 3 ≤ y (e t).1 ∧ y (e t).1 ≤ (k.val + 1 : ℝ) * 3 := by
    intro t
    have ht := hy (e t).1 (e t).2
    exact cover ht.1 5 (by decide) (by push_cast; linarith only [ht.2])
  choose box hbox using hit
  obtain ⟨t1, t2, htne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by decide)
  have hb1 := hbox t1
  have hb2 := hbox t2
  rw [heq] at hb1
  have hne : (e t1).1 ≠ (e t2).1 := fun h => htne (e.injective (Subtype.ext h))
  have hx1 := hx (e t1).1 (e t1).2
  have hx2 := hx (e t2).1 (e t2).2
  have hsx := sq_span hx1 hx2
  have hsy := sq_span (lo := ((box t2).val : ℝ) * 3) (w := 3)
    ⟨hb1.1, by linarith only [hb1.2]⟩ ⟨hb2.1, by linarith only [hb2.2]⟩
  linarith [hp (e t1).1 (e t2).1 hne]

private lemma double_cell {dx dy : ℝ} (hx : |dx| ≤ 5) (hy : |dy| ≤ 5)
    (sep : 34 ≤ dx ^ 2 + dy ^ 2) : 3 ≤ |dx| ∧ 3 ≤ |dy| := by
  have xx := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5)).2 hx
  have yy := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5)).2 hy
  constructor <;> apply (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp <;>
    simp only [sq_abs] at * <;> linarith

private lemma corner_conflict {x y X Y a b : ℝ} (hx : |x - a| ≤ 2) (hy : |y - b| ≤ 2)
    (hX : |X - a| ≤ 2) (hY : |Y - b| ≤ 2) : (x - X) ^ 2 + (y - Y) ^ 2 < 34 := by
  rw [abs_le] at hx hy hX hY
  have xx := sq_span (a := x) (b := X) (lo := a - 2) (w := 4) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have yy := sq_span (a := y) (b := Y) (lo := b - 2) (w := 4) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  linarith

/-! ## 2. Radius-1/4 Local Secant-Dual Contradiction -/

private def intNonNeg : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false

private def intLe (a b : Int) : Bool := intNonNeg (Int.sub b a)
private def intLt (a b : Int) : Bool := intNonNeg (Int.sub b (Int.add a 1))

private lemma intAdd_cast (a b : Int) : ((Int.add a b : Int) : ℝ) = (a : ℝ) + (b : ℝ) := by
  change ((a + b : Int) : ℝ) = _; push_cast; rfl

private lemma intSub_cast (a b : Int) : ((Int.sub a b : Int) : ℝ) = (a : ℝ) - (b : ℝ) := by
  change ((a - b : Int) : ℝ) = _; push_cast; rfl

private lemma intMul_cast (a b : Int) : ((Int.mul a b : Int) : ℝ) = (a : ℝ) * (b : ℝ) := by
  change ((a * b : Int) : ℝ) = _; push_cast; rfl

private lemma intNeg_cast (a : Int) : ((Int.neg a : Int) : ℝ) = -(a : ℝ) := by
  change ((-a : Int) : ℝ) = _; push_cast; rfl

private lemma intNonNeg_sound {a : Int} (h : intNonNeg a = true) : (0 : ℝ) ≤ (a : ℝ) := by
  cases a with
  | ofNat _ => simp
  | negSucc _ => simp [intNonNeg] at h

private lemma intNonNeg_false {a : Int} (h : intNonNeg a = false) : (a : ℝ) ≤ 0 := by
  cases a with
  | ofNat _ => simp [intNonNeg] at h
  | negSucc n =>
    have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [Int.cast_negSucc]
    linarith

private lemma intLe_sound {a b : Int} (h : intLe a b = true) : (a : ℝ) ≤ (b : ℝ) := by
  have h1 := intNonNeg_sound h
  rw [intSub_cast] at h1
  linarith

private lemma intLe_false {a b : Int} (h : intLe a b = false) : (b : ℝ) ≤ (a : ℝ) := by
  have h1 := intNonNeg_false h
  rw [intSub_cast] at h1
  linarith

private lemma intLt_sound {a b : Int} (h : intLt a b = true) : (a : ℝ) < (b : ℝ) := by
  have h1 := intLe_sound h
  rw [intAdd_cast] at h1
  push_cast at h1
  linarith

private structure Vec24 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  c8 : Int
  c9 : Int
  c10 : Int
  c11 : Int
  c12 : Int
  c13 : Int
  c14 : Int
  c15 : Int
  c16 : Int
  c17 : Int
  c18 : Int
  c19 : Int
  c20 : Int
  c21 : Int
  c22 : Int
  c23 : Int

private def zeroVec : Vec24 := .mk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
private def initLo : Vec24 := .mk (0) (0) (-1000) (0) (-1000) (-1000) (-1000) (-1000) (0) (-1000) (-1000) (-1000) (-1000) (-1000) (-1000) (-1000) (0) (-1000) (-1000) (-1000) (-1000) (-1000) (-1000) (-1000)
private def initHi : Vec24 := .mk (1000) (1000) (1000) (1000) (1000) (1000) (0) (1000) (1000) (1000) (1000) (1000) (1000) (1000) (0) (1000) (1000) (1000) (1000) (1000) (1000) (0) (0) (0)

private def Vec24.get (v : Vec24) : Nat → Int
  | 0 => v.c0
  | 1 => v.c1
  | 2 => v.c2
  | 3 => v.c3
  | 4 => v.c4
  | 5 => v.c5
  | 6 => v.c6
  | 7 => v.c7
  | 8 => v.c8
  | 9 => v.c9
  | 10 => v.c10
  | 11 => v.c11
  | 12 => v.c12
  | 13 => v.c13
  | 14 => v.c14
  | 15 => v.c15
  | 16 => v.c16
  | 17 => v.c17
  | 18 => v.c18
  | 19 => v.c19
  | 20 => v.c20
  | 21 => v.c21
  | 22 => v.c22
  | _ => v.c23

private def Vec24.addAt (v : Vec24) (k : Nat) (d : Int) : Vec24 :=
  match k with
  | 0 => { v with c0 := Int.add v.c0 d }
  | 1 => { v with c1 := Int.add v.c1 d }
  | 2 => { v with c2 := Int.add v.c2 d }
  | 3 => { v with c3 := Int.add v.c3 d }
  | 4 => { v with c4 := Int.add v.c4 d }
  | 5 => { v with c5 := Int.add v.c5 d }
  | 6 => { v with c6 := Int.add v.c6 d }
  | 7 => { v with c7 := Int.add v.c7 d }
  | 8 => { v with c8 := Int.add v.c8 d }
  | 9 => { v with c9 := Int.add v.c9 d }
  | 10 => { v with c10 := Int.add v.c10 d }
  | 11 => { v with c11 := Int.add v.c11 d }
  | 12 => { v with c12 := Int.add v.c12 d }
  | 13 => { v with c13 := Int.add v.c13 d }
  | 14 => { v with c14 := Int.add v.c14 d }
  | 15 => { v with c15 := Int.add v.c15 d }
  | 16 => { v with c16 := Int.add v.c16 d }
  | 17 => { v with c17 := Int.add v.c17 d }
  | 18 => { v with c18 := Int.add v.c18 d }
  | 19 => { v with c19 := Int.add v.c19 d }
  | 20 => { v with c20 := Int.add v.c20 d }
  | 21 => { v with c21 := Int.add v.c21 d }
  | 22 => { v with c22 := Int.add v.c22 d }
  | _ => { v with c23 := Int.add v.c23 d }

private def Vec24.minAt (v : Vec24) (k : Nat) (d : Int) : Vec24 :=
  match k with
  | 0 => if intLe d v.c0 then { v with c0 := d } else v
  | 1 => if intLe d v.c1 then { v with c1 := d } else v
  | 2 => if intLe d v.c2 then { v with c2 := d } else v
  | 3 => if intLe d v.c3 then { v with c3 := d } else v
  | 4 => if intLe d v.c4 then { v with c4 := d } else v
  | 5 => if intLe d v.c5 then { v with c5 := d } else v
  | 6 => if intLe d v.c6 then { v with c6 := d } else v
  | 7 => if intLe d v.c7 then { v with c7 := d } else v
  | 8 => if intLe d v.c8 then { v with c8 := d } else v
  | 9 => if intLe d v.c9 then { v with c9 := d } else v
  | 10 => if intLe d v.c10 then { v with c10 := d } else v
  | 11 => if intLe d v.c11 then { v with c11 := d } else v
  | 12 => if intLe d v.c12 then { v with c12 := d } else v
  | 13 => if intLe d v.c13 then { v with c13 := d } else v
  | 14 => if intLe d v.c14 then { v with c14 := d } else v
  | 15 => if intLe d v.c15 then { v with c15 := d } else v
  | 16 => if intLe d v.c16 then { v with c16 := d } else v
  | 17 => if intLe d v.c17 then { v with c17 := d } else v
  | 18 => if intLe d v.c18 then { v with c18 := d } else v
  | 19 => if intLe d v.c19 then { v with c19 := d } else v
  | 20 => if intLe d v.c20 then { v with c20 := d } else v
  | 21 => if intLe d v.c21 then { v with c21 := d } else v
  | 22 => if intLe d v.c22 then { v with c22 := d } else v
  | _ => if intLe d v.c23 then { v with c23 := d } else v

private def Vec24.maxAt (v : Vec24) (k : Nat) (d : Int) : Vec24 :=
  match k with
  | 0 => if intLe v.c0 d then { v with c0 := d } else v
  | 1 => if intLe v.c1 d then { v with c1 := d } else v
  | 2 => if intLe v.c2 d then { v with c2 := d } else v
  | 3 => if intLe v.c3 d then { v with c3 := d } else v
  | 4 => if intLe v.c4 d then { v with c4 := d } else v
  | 5 => if intLe v.c5 d then { v with c5 := d } else v
  | 6 => if intLe v.c6 d then { v with c6 := d } else v
  | 7 => if intLe v.c7 d then { v with c7 := d } else v
  | 8 => if intLe v.c8 d then { v with c8 := d } else v
  | 9 => if intLe v.c9 d then { v with c9 := d } else v
  | 10 => if intLe v.c10 d then { v with c10 := d } else v
  | 11 => if intLe v.c11 d then { v with c11 := d } else v
  | 12 => if intLe v.c12 d then { v with c12 := d } else v
  | 13 => if intLe v.c13 d then { v with c13 := d } else v
  | 14 => if intLe v.c14 d then { v with c14 := d } else v
  | 15 => if intLe v.c15 d then { v with c15 := d } else v
  | 16 => if intLe v.c16 d then { v with c16 := d } else v
  | 17 => if intLe v.c17 d then { v with c17 := d } else v
  | 18 => if intLe v.c18 d then { v with c18 := d } else v
  | 19 => if intLe v.c19 d then { v with c19 := d } else v
  | 20 => if intLe v.c20 d then { v with c20 := d } else v
  | 21 => if intLe v.c21 d then { v with c21 := d } else v
  | 22 => if intLe v.c22 d then { v with c22 := d } else v
  | _ => if intLe v.c23 d then { v with c23 := d } else v

private def LoValid (lo : Vec24) (Z : Fin 24 → ℝ) : Prop :=
  (lo.c0 : ℝ) ≤ Z 0 ∧
  (lo.c1 : ℝ) ≤ Z 1 ∧
  (lo.c2 : ℝ) ≤ Z 2 ∧
  (lo.c3 : ℝ) ≤ Z 3 ∧
  (lo.c4 : ℝ) ≤ Z 4 ∧
  (lo.c5 : ℝ) ≤ Z 5 ∧
  (lo.c6 : ℝ) ≤ Z 6 ∧
  (lo.c7 : ℝ) ≤ Z 7 ∧
  (lo.c8 : ℝ) ≤ Z 8 ∧
  (lo.c9 : ℝ) ≤ Z 9 ∧
  (lo.c10 : ℝ) ≤ Z 10 ∧
  (lo.c11 : ℝ) ≤ Z 11 ∧
  (lo.c12 : ℝ) ≤ Z 12 ∧
  (lo.c13 : ℝ) ≤ Z 13 ∧
  (lo.c14 : ℝ) ≤ Z 14 ∧
  (lo.c15 : ℝ) ≤ Z 15 ∧
  (lo.c16 : ℝ) ≤ Z 16 ∧
  (lo.c17 : ℝ) ≤ Z 17 ∧
  (lo.c18 : ℝ) ≤ Z 18 ∧
  (lo.c19 : ℝ) ≤ Z 19 ∧
  (lo.c20 : ℝ) ≤ Z 20 ∧
  (lo.c21 : ℝ) ≤ Z 21 ∧
  (lo.c22 : ℝ) ≤ Z 22 ∧
  (lo.c23 : ℝ) ≤ Z 23

private def HiValid (hi : Vec24) (Z : Fin 24 → ℝ) : Prop :=
  Z 0 ≤ (hi.c0 : ℝ) ∧
  Z 1 ≤ (hi.c1 : ℝ) ∧
  Z 2 ≤ (hi.c2 : ℝ) ∧
  Z 3 ≤ (hi.c3 : ℝ) ∧
  Z 4 ≤ (hi.c4 : ℝ) ∧
  Z 5 ≤ (hi.c5 : ℝ) ∧
  Z 6 ≤ (hi.c6 : ℝ) ∧
  Z 7 ≤ (hi.c7 : ℝ) ∧
  Z 8 ≤ (hi.c8 : ℝ) ∧
  Z 9 ≤ (hi.c9 : ℝ) ∧
  Z 10 ≤ (hi.c10 : ℝ) ∧
  Z 11 ≤ (hi.c11 : ℝ) ∧
  Z 12 ≤ (hi.c12 : ℝ) ∧
  Z 13 ≤ (hi.c13 : ℝ) ∧
  Z 14 ≤ (hi.c14 : ℝ) ∧
  Z 15 ≤ (hi.c15 : ℝ) ∧
  Z 16 ≤ (hi.c16 : ℝ) ∧
  Z 17 ≤ (hi.c17 : ℝ) ∧
  Z 18 ≤ (hi.c18 : ℝ) ∧
  Z 19 ≤ (hi.c19 : ℝ) ∧
  Z 20 ≤ (hi.c20 : ℝ) ∧
  Z 21 ≤ (hi.c21 : ℝ) ∧
  Z 22 ≤ (hi.c22 : ℝ) ∧
  Z 23 ≤ (hi.c23 : ℝ)

private lemma LoValid.get {lo : Vec24} {Z : Fin 24 → ℝ} (h : LoValid lo Z)
    (k : Nat) (hk : k < 24) : (lo.get k : ℝ) ≤ Z ⟨k, hk⟩ := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
  interval_cases k <;> assumption

private lemma HiValid.get {hi : Vec24} {Z : Fin 24 → ℝ} (h : HiValid hi Z)
    (k : Nat) (hk : k < 24) : Z ⟨k, hk⟩ ≤ (hi.get k : ℝ) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
  interval_cases k <;> assumption

set_option maxHeartbeats 2000000 in
private lemma HiValid.minAt {hi : Vec24} {Z : Fin 24 → ℝ} (hhi : HiValid hi Z)
    {k : Nat} (hk : k < 24) {d : Int} (hd : Z ⟨k, hk⟩ ≤ (d : ℝ)) :
    HiValid (hi.minAt k d) Z := by
  rcases hhi with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
  have hhi : HiValid hi Z := ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
  match k with
  | 0 =>
    change HiValid (if intLe d hi.c0 then { hi with c0 := d } else hi) Z
    by_cases hcmp : intLe d hi.c0 = true
    · rw [ite_eq_left hcmp]; exact ⟨hd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 1 =>
    change HiValid (if intLe d hi.c1 then { hi with c1 := d } else hi) Z
    by_cases hcmp : intLe d hi.c1 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, hd, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 2 =>
    change HiValid (if intLe d hi.c2 then { hi with c2 := d } else hi) Z
    by_cases hcmp : intLe d hi.c2 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, hd, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 3 =>
    change HiValid (if intLe d hi.c3 then { hi with c3 := d } else hi) Z
    by_cases hcmp : intLe d hi.c3 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, hd, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 4 =>
    change HiValid (if intLe d hi.c4 then { hi with c4 := d } else hi) Z
    by_cases hcmp : intLe d hi.c4 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, hd, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 5 =>
    change HiValid (if intLe d hi.c5 then { hi with c5 := d } else hi) Z
    by_cases hcmp : intLe d hi.c5 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, hd, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 6 =>
    change HiValid (if intLe d hi.c6 then { hi with c6 := d } else hi) Z
    by_cases hcmp : intLe d hi.c6 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, hd, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 7 =>
    change HiValid (if intLe d hi.c7 then { hi with c7 := d } else hi) Z
    by_cases hcmp : intLe d hi.c7 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, hd, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 8 =>
    change HiValid (if intLe d hi.c8 then { hi with c8 := d } else hi) Z
    by_cases hcmp : intLe d hi.c8 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, hd, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 9 =>
    change HiValid (if intLe d hi.c9 then { hi with c9 := d } else hi) Z
    by_cases hcmp : intLe d hi.c9 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hd, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 10 =>
    change HiValid (if intLe d hi.c10 then { hi with c10 := d } else hi) Z
    by_cases hcmp : intLe d hi.c10 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hd, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 11 =>
    change HiValid (if intLe d hi.c11 then { hi with c11 := d } else hi) Z
    by_cases hcmp : intLe d hi.c11 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hd, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 12 =>
    change HiValid (if intLe d hi.c12 then { hi with c12 := d } else hi) Z
    by_cases hcmp : intLe d hi.c12 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hd, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 13 =>
    change HiValid (if intLe d hi.c13 then { hi with c13 := d } else hi) Z
    by_cases hcmp : intLe d hi.c13 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hd, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 14 =>
    change HiValid (if intLe d hi.c14 then { hi with c14 := d } else hi) Z
    by_cases hcmp : intLe d hi.c14 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hd, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 15 =>
    change HiValid (if intLe d hi.c15 then { hi with c15 := d } else hi) Z
    by_cases hcmp : intLe d hi.c15 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hd, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 16 =>
    change HiValid (if intLe d hi.c16 then { hi with c16 := d } else hi) Z
    by_cases hcmp : intLe d hi.c16 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hd, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 17 =>
    change HiValid (if intLe d hi.c17 then { hi with c17 := d } else hi) Z
    by_cases hcmp : intLe d hi.c17 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hd, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 18 =>
    change HiValid (if intLe d hi.c18 then { hi with c18 := d } else hi) Z
    by_cases hcmp : intLe d hi.c18 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hd, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 19 =>
    change HiValid (if intLe d hi.c19 then { hi with c19 := d } else hi) Z
    by_cases hcmp : intLe d hi.c19 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, hd, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 20 =>
    change HiValid (if intLe d hi.c20 then { hi with c20 := d } else hi) Z
    by_cases hcmp : intLe d hi.c20 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, hd, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 21 =>
    change HiValid (if intLe d hi.c21 then { hi with c21 := d } else hi) Z
    by_cases hcmp : intLe d hi.c21 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, hd, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 22 =>
    change HiValid (if intLe d hi.c22 then { hi with c22 := d } else hi) Z
    by_cases hcmp : intLe d hi.c22 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, hd, h23⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | 23 =>
    change HiValid (if intLe d hi.c23 then { hi with c23 := d } else hi) Z
    by_cases hcmp : intLe d hi.c23 = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, hd⟩
    · rw [ite_eq_right hcmp]; exact hhi
  | _ + 24 => omega

set_option maxHeartbeats 2000000 in
private lemma LoValid.maxAt {lo : Vec24} {Z : Fin 24 → ℝ} (hlo : LoValid lo Z)
    {k : Nat} (hk : k < 24) {d : Int} (hd : (d : ℝ) ≤ Z ⟨k, hk⟩) :
    LoValid (lo.maxAt k d) Z := by
  rcases hlo with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
  have hlo : LoValid lo Z := ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
  match k with
  | 0 =>
    change LoValid (if intLe lo.c0 d then { lo with c0 := d } else lo) Z
    by_cases hcmp : intLe lo.c0 d = true
    · rw [ite_eq_left hcmp]; exact ⟨hd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 1 =>
    change LoValid (if intLe lo.c1 d then { lo with c1 := d } else lo) Z
    by_cases hcmp : intLe lo.c1 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, hd, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 2 =>
    change LoValid (if intLe lo.c2 d then { lo with c2 := d } else lo) Z
    by_cases hcmp : intLe lo.c2 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, hd, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 3 =>
    change LoValid (if intLe lo.c3 d then { lo with c3 := d } else lo) Z
    by_cases hcmp : intLe lo.c3 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, hd, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 4 =>
    change LoValid (if intLe lo.c4 d then { lo with c4 := d } else lo) Z
    by_cases hcmp : intLe lo.c4 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, hd, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 5 =>
    change LoValid (if intLe lo.c5 d then { lo with c5 := d } else lo) Z
    by_cases hcmp : intLe lo.c5 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, hd, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 6 =>
    change LoValid (if intLe lo.c6 d then { lo with c6 := d } else lo) Z
    by_cases hcmp : intLe lo.c6 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, hd, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 7 =>
    change LoValid (if intLe lo.c7 d then { lo with c7 := d } else lo) Z
    by_cases hcmp : intLe lo.c7 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, hd, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 8 =>
    change LoValid (if intLe lo.c8 d then { lo with c8 := d } else lo) Z
    by_cases hcmp : intLe lo.c8 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, hd, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 9 =>
    change LoValid (if intLe lo.c9 d then { lo with c9 := d } else lo) Z
    by_cases hcmp : intLe lo.c9 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hd, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 10 =>
    change LoValid (if intLe lo.c10 d then { lo with c10 := d } else lo) Z
    by_cases hcmp : intLe lo.c10 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hd, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 11 =>
    change LoValid (if intLe lo.c11 d then { lo with c11 := d } else lo) Z
    by_cases hcmp : intLe lo.c11 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hd, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 12 =>
    change LoValid (if intLe lo.c12 d then { lo with c12 := d } else lo) Z
    by_cases hcmp : intLe lo.c12 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hd, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 13 =>
    change LoValid (if intLe lo.c13 d then { lo with c13 := d } else lo) Z
    by_cases hcmp : intLe lo.c13 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hd, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 14 =>
    change LoValid (if intLe lo.c14 d then { lo with c14 := d } else lo) Z
    by_cases hcmp : intLe lo.c14 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hd, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 15 =>
    change LoValid (if intLe lo.c15 d then { lo with c15 := d } else lo) Z
    by_cases hcmp : intLe lo.c15 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hd, h16, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 16 =>
    change LoValid (if intLe lo.c16 d then { lo with c16 := d } else lo) Z
    by_cases hcmp : intLe lo.c16 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hd, h17, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 17 =>
    change LoValid (if intLe lo.c17 d then { lo with c17 := d } else lo) Z
    by_cases hcmp : intLe lo.c17 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hd, h18, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 18 =>
    change LoValid (if intLe lo.c18 d then { lo with c18 := d } else lo) Z
    by_cases hcmp : intLe lo.c18 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hd, h19, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 19 =>
    change LoValid (if intLe lo.c19 d then { lo with c19 := d } else lo) Z
    by_cases hcmp : intLe lo.c19 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, hd, h20, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 20 =>
    change LoValid (if intLe lo.c20 d then { lo with c20 := d } else lo) Z
    by_cases hcmp : intLe lo.c20 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, hd, h21, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 21 =>
    change LoValid (if intLe lo.c21 d then { lo with c21 := d } else lo) Z
    by_cases hcmp : intLe lo.c21 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, hd, h22, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 22 =>
    change LoValid (if intLe lo.c22 d then { lo with c22 := d } else lo) Z
    by_cases hcmp : intLe lo.c22 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, hd, h23⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | 23 =>
    change LoValid (if intLe lo.c23 d then { lo with c23 := d } else lo) Z
    by_cases hcmp : intLe lo.c23 d = true
    · rw [ite_eq_left hcmp]; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, hd⟩
    · rw [ite_eq_right hcmp]; exact hlo
  | _ + 24 => omega

private def dotVec (c : Vec24) (Z : Fin 24 → ℝ) : ℝ :=
  (c.c0 : ℝ) * Z 0 +
  (c.c1 : ℝ) * Z 1 +
  (c.c2 : ℝ) * Z 2 +
  (c.c3 : ℝ) * Z 3 +
  (c.c4 : ℝ) * Z 4 +
  (c.c5 : ℝ) * Z 5 +
  (c.c6 : ℝ) * Z 6 +
  (c.c7 : ℝ) * Z 7 +
  (c.c8 : ℝ) * Z 8 +
  (c.c9 : ℝ) * Z 9 +
  (c.c10 : ℝ) * Z 10 +
  (c.c11 : ℝ) * Z 11 +
  (c.c12 : ℝ) * Z 12 +
  (c.c13 : ℝ) * Z 13 +
  (c.c14 : ℝ) * Z 14 +
  (c.c15 : ℝ) * Z 15 +
  (c.c16 : ℝ) * Z 16 +
  (c.c17 : ℝ) * Z 17 +
  (c.c18 : ℝ) * Z 18 +
  (c.c19 : ℝ) * Z 19 +
  (c.c20 : ℝ) * Z 20 +
  (c.c21 : ℝ) * Z 21 +
  (c.c22 : ℝ) * Z 22 +
  (c.c23 : ℝ) * Z 23

private lemma dotVec_zero (Z : Fin 24 → ℝ) : dotVec zeroVec Z = 0 := by
  simp [dotVec, zeroVec]

private lemma dotVec_addAt (c : Vec24) (k : Nat) (hk : k < 24) (d : Int) (Z : Fin 24 → ℝ) :
    dotVec (c.addAt k d) Z = dotVec c Z + (d : ℝ) * Z ⟨k, hk⟩ := by
  interval_cases k <;> dsimp [dotVec, Vec24.addAt] <;> push_cast <;> ring

private def edgesList : List (Nat × Nat × Int × Int) :=
  [(0, 2, (5 : Int), (3 : Int)), (2, 5, (5 : Int), (3 : Int)), (5, 7, (5 : Int), (3 : Int)), (7, 9, (-5 : Int), (3 : Int)), (9, 10, (-5 : Int), (3 : Int)), (10, 8, (-5 : Int), (-3 : Int)), (8, 6, (5 : Int), (-3 : Int)), (6, 5, (5 : Int), (-3 : Int)), (5, 3, (5 : Int), (-3 : Int)), (3, 1, (-5 : Int), (-3 : Int)), (1, 2, (-5 : Int), (3 : Int)), (2, 4, (-5 : Int), (3 : Int)), (4, 6, (5 : Int), (3 : Int)), (6, 9, (5 : Int), (3 : Int)), (9, 11, (5 : Int), (3 : Int))]

private lemma edgesList_sound {i j : Nat} {dx dy : Int}
    (hmem : (i, j, dx, dy) ∈ edgesList) :
    ∃ hi : i < 12, ∃ hj : j < 12, i ≠ j ∧
      ((node ⟨i, hi⟩).1 : ℝ) + (dx : ℝ) = ((node ⟨j, hj⟩).1 : ℝ) ∧
      ((node ⟨i, hi⟩).2 : ℝ) + (dy : ℝ) = ((node ⟨j, hj⟩).2 : ℝ) ∧
      (dx : ℝ) ^ 2 + (dy : ℝ) ^ 2 = 34 := by
  simp only [edgesList, List.mem_cons] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first
    | contradiction
    | (obtain ⟨rfl, rfl, rfl, rfl⟩ := h
       refine ⟨by omega, by omega, by decide, by norm_num [node], by norm_num [node], by norm_num⟩)

private def mkEdgeRow (lo hi : Vec24) (e : Nat × Nat × Int × Int) : Nat × Nat × Int × Int × Int :=
  let (i, j, dx, dy) := e
  let lx := Int.sub (lo.get (Nat.mul 2 j)) (hi.get (Nat.mul 2 i))
  let hx := Int.sub (hi.get (Nat.mul 2 j)) (lo.get (Nat.mul 2 i))
  let ly := Int.sub (lo.get (Nat.add (Nat.mul 2 j) 1)) (hi.get (Nat.add (Nat.mul 2 i) 1))
  let hy := Int.sub (hi.get (Nat.add (Nat.mul 2 j) 1)) (lo.get (Nat.add (Nat.mul 2 i) 1))
  let cx := Int.sub (Int.mul (-8000) dx) (Int.add lx hx)
  let cy := Int.sub (Int.mul (-8000) dy) (Int.add ly hy)
  let bval := Int.neg (Int.add (Int.mul lx hx) (Int.mul ly hy))
  (i, j, cx, cy, bval)

private def getRow : List (Nat × Nat × Int × Int × Int) → Nat → Option (Nat × Nat × Int × Int × Int)
  | [], _ => none
  | x :: xs, k => match k with | 0 => some x | n + 1 => getRow xs n

private lemma getRow_mem : ∀ (xs : List (Nat × Nat × Int × Int × Int)) (n : Nat)
    (r : Nat × Nat × Int × Int × Int), getRow xs n = some r → r ∈ xs
  | [], _, _, h => by simp [getRow] at h
  | x :: xs, 0, r, h => by simp [getRow] at h; subst h; exact List.Mem.head xs
  | _ :: xs, n + 1, r, h => List.Mem.tail _ (getRow_mem xs n r h)

private def RowOk (Z : Fin 24 → ℝ) : Nat × Nat × Int × Int × Int → Prop
  | (i, j, cx, cy, bval) =>
    ∃ hix : 2 * i < 24, ∃ hjx : 2 * j < 24, ∃ hiy : 2 * i + 1 < 24, ∃ hjy : 2 * j + 1 < 24,
      (cx : ℝ) * (Z ⟨2 * j, hjx⟩ - Z ⟨2 * i, hix⟩) +
      (cy : ℝ) * (Z ⟨2 * j + 1, hjy⟩ - Z ⟨2 * i + 1, hiy⟩) ≤ (bval : ℝ)

private lemma secant_ineq {t l h : ℝ} (hl : l ≤ t) (hh : t ≤ h) :
    t ^ 2 ≤ (l + h) * t - l * h := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]

private lemma mkEdgeRow_sound {vx vy : Fin 12 → ℝ} {Z : Fin 24 → ℝ} {M : ℝ}
    (hM0 : 0 < M) (hM4 : M ≤ 1 / 4)
    (hZx : ∀ i : Fin 12, Z ⟨2 * i.val, by omega⟩ = 1000 * vx i / M)
    (hZy : ∀ i : Fin 12, Z ⟨2 * i.val + 1, by omega⟩ = 1000 * vy i / M)
    (hp : ∀ i j : Fin 12, i ≠ j →
      34 < (((node j).1 : ℝ) + vx j - ((node i).1 + vx i)) ^ 2 +
           (((node j).2 : ℝ) + vy j - ((node i).2 + vy i)) ^ 2)
    {lo hi : Vec24} (hlo : LoValid lo Z) (hhi : HiValid hi Z)
    {e : Nat × Nat × Int × Int} (he : e ∈ edgesList) :
    RowOk Z (mkEdgeRow lo hi e) := by
  rcases e with ⟨i, j, dx, dy⟩
  obtain ⟨hi12, hj12, hne, hxEq, hyEq, hd2⟩ := edgesList_sound he
  have hix : 2 * i < 24 := by omega
  have hjx : 2 * j < 24 := by omega
  have hiy : 2 * i + 1 < 24 := by omega
  have hjy : 2 * j + 1 < 24 := by omega
  refine ⟨hix, hjx, hiy, hjy, ?_⟩
  let ii : Fin 12 := ⟨i, hi12⟩
  let jj : Fin 12 := ⟨j, hj12⟩
  have hneFin : ii ≠ jj := fun h => hne (congrArg Fin.val h)
  have hsep := hp ii jj hneFin
  set tx : ℝ := Z ⟨2 * j, hjx⟩ - Z ⟨2 * i, hix⟩
  set ty : ℝ := Z ⟨2 * j + 1, hjy⟩ - Z ⟨2 * i + 1, hiy⟩
  have htx : 1000 * (vx jj - vx ii) = M * tx := by
    have a := hZx jj; have b := hZx ii
    dsimp [ii, jj] at a b
    have hMne : M ≠ 0 := hM0.ne'
    calc 1000 * (vx jj - vx ii)
        = M * (1000 * vx jj / M - 1000 * vx ii / M) := by field_simp
      _ = M * tx := by rw [← a, ← b]
  have hty : 1000 * (vy jj - vy ii) = M * ty := by
    have a := hZy jj; have b := hZy ii
    dsimp [ii, jj] at a b
    have hMne : M ≠ 0 := hM0.ne'
    calc 1000 * (vy jj - vy ii)
        = M * (1000 * vy jj / M - 1000 * vy ii / M) := by field_simp
      _ = M * ty := by rw [← a, ← b]
  have hxNode : ((node jj).1 : ℝ) + vx jj - ((node ii).1 + vx ii) = (dx : ℝ) + (vx jj - vx ii) := by
    linarith [hxEq]
  have hyNode : ((node jj).2 : ℝ) + vy jj - ((node ii).2 + vy ii) = (dy : ℝ) + (vy jj - vy ii) := by
    linarith [hyEq]
  have hquadM : 0 < 2000 * M * ((dx : ℝ) * tx + (dy : ℝ) * ty) + M ^ 2 * (tx ^ 2 + ty ^ 2) := by
    rw [hxNode, hyNode] at hsep
    have hmul : 34 * (1000 : ℝ) ^ 2 <
        (1000 * (dx : ℝ) + 1000 * (vx jj - vx ii)) ^ 2 +
        (1000 * (dy : ℝ) + 1000 * (vy jj - vy ii)) ^ 2 := by nlinarith only [hsep]
    rw [htx, hty] at hmul
    nlinarith only [hmul, hd2]
  have hquad1 : 0 ≤ 8000 * ((dx : ℝ) * tx + (dy : ℝ) * ty) + (tx ^ 2 + ty ^ 2) := by
    have hdiv : 0 < 2000 * ((dx : ℝ) * tx + (dy : ℝ) * ty) + M * (tx ^ 2 + ty ^ 2) := by
      by_contra! hle
      have : M * (2000 * ((dx : ℝ) * tx + (dy : ℝ) * ty) + M * (tx ^ 2 + ty ^ 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hM0.le hle
      nlinarith only [this, hquadM]
    have hMle : 4 * M * (tx ^ 2 + ty ^ 2) ≤ tx ^ 2 + ty ^ 2 := by
      nlinarith only [hM4, sq_nonneg tx, sq_nonneg ty]
    nlinarith only [hdiv, hMle]
  let lx := Int.sub (lo.get (Nat.mul 2 j)) (hi.get (Nat.mul 2 i))
  let hx := Int.sub (hi.get (Nat.mul 2 j)) (lo.get (Nat.mul 2 i))
  let ly := Int.sub (lo.get (Nat.add (Nat.mul 2 j) 1)) (hi.get (Nat.add (Nat.mul 2 i) 1))
  let hy := Int.sub (hi.get (Nat.add (Nat.mul 2 j) 1)) (lo.get (Nat.add (Nat.mul 2 i) 1))
  have hlx : (lx : ℝ) ≤ tx := by
    dsimp [lx, tx]
    change ((Int.sub (lo.get (2 * j)) (hi.get (2 * i))) : ℝ) ≤ _
    rw [intSub_cast]
    have a : (lo.get (2 * j) : ℝ) ≤ Z ⟨2 * j, hjx⟩ := hlo.get (2 * j) hjx
    have b : Z ⟨2 * i, hix⟩ ≤ (hi.get (2 * i) : ℝ) := hhi.get (2 * i) hix
    linarith only [a, b]
  have hhx : tx ≤ (hx : ℝ) := by
    dsimp [hx, tx]
    change _ ≤ ((Int.sub (hi.get (2 * j)) (lo.get (2 * i))) : ℝ)
    rw [intSub_cast]
    have a : Z ⟨2 * j, hjx⟩ ≤ (hi.get (2 * j) : ℝ) := hhi.get (2 * j) hjx
    have b : (lo.get (2 * i) : ℝ) ≤ Z ⟨2 * i, hix⟩ := hlo.get (2 * i) hix
    linarith only [a, b]
  have hly : (ly : ℝ) ≤ ty := by
    dsimp [ly, ty]
    change ((Int.sub (lo.get (2 * j + 1)) (hi.get (2 * i + 1))) : ℝ) ≤ _
    rw [intSub_cast]
    have a : (lo.get (2 * j + 1) : ℝ) ≤ Z ⟨2 * j + 1, hjy⟩ := hlo.get (2 * j + 1) hjy
    have b : Z ⟨2 * i + 1, hiy⟩ ≤ (hi.get (2 * i + 1) : ℝ) := hhi.get (2 * i + 1) hiy
    linarith only [a, b]
  have hhy : ty ≤ (hy : ℝ) := by
    dsimp [hy, ty]
    change _ ≤ ((Int.sub (hi.get (2 * j + 1)) (lo.get (2 * i + 1))) : ℝ)
    rw [intSub_cast]
    have a : Z ⟨2 * j + 1, hjy⟩ ≤ (hi.get (2 * j + 1) : ℝ) := hhi.get (2 * j + 1) hjy
    have b : (lo.get (2 * i + 1) : ℝ) ≤ Z ⟨2 * i + 1, hiy⟩ := hlo.get (2 * i + 1) hiy
    linarith only [a, b]
  have sx := secant_ineq hlx hhx
  have sy := secant_ineq hly hhy
  dsimp [mkEdgeRow]
  change (Int.sub (Int.mul (-8000) dx) (Int.add lx hx) : ℝ) * tx +
         (Int.sub (Int.mul (-8000) dy) (Int.add ly hy) : ℝ) * ty ≤
         (Int.neg (Int.add (Int.mul lx hx) (Int.mul ly hy)) : ℝ)
  rw [intSub_cast, intSub_cast, intMul_cast, intMul_cast, intAdd_cast, intAdd_cast,
      intNeg_cast, intAdd_cast, intMul_cast, intMul_cast]
  push_cast
  linarith only [hquad1, sx, sy]

private def accumEdges (rows : List (Nat × Nat × Int × Int × Int)) (sp : List (Nat × Int))
    (res : Vec24) (accB : Int) : Option (Vec24 × Int) :=
  match sp with
  | [] => some (res, accB)
  | (eIdx, lv) :: rest =>
    match getRow rows eIdx with
    | none => none
    | some (i, j, cx, cy, bval) =>
      if intLe lv 0 then none
      else
        let lc := Int.mul lv cx
        let ld := Int.mul lv cy
        let r1 := res.addAt (Nat.mul 2 i) lc
        let r2 := r1.addAt (Nat.mul 2 j) (Int.neg lc)
        let r3 := r2.addAt (Nat.add (Nat.mul 2 i) 1) ld
        let r4 := r3.addAt (Nat.add (Nat.mul 2 j) 1) (Int.neg ld)
        accumEdges rows rest r4 (Int.add accB (Int.mul lv bval))

private lemma accumEdges_sound {Z : Fin 24 → ℝ} {rows : List (Nat × Nat × Int × Int × Int)}
    (hrows : ∀ r ∈ rows, RowOk Z r) :
    ∀ (sp : List (Nat × Int)) {res res' : Vec24} {accB accB' : Int},
      accumEdges rows sp res accB = some (res', accB') →
      dotVec res Z + (accB : ℝ) ≤ dotVec res' Z + (accB' : ℝ)
  | [], res, res', accB, accB', h => by
    simp only [accumEdges, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact le_rfl
  | (eIdx, lv) :: rest, res, res', accB, accB', h => by
    dsimp [accumEdges] at h
    cases hrow : getRow rows eIdx with
    | none => simp [hrow] at h
    | some row =>
      rw [hrow] at h
      rcases row with ⟨i, j, cx, cy, bval⟩
      dsimp at h
      by_cases hle : intLe lv 0 = true
      · simp [hle] at h
      · have hlef : intLe lv 0 = false := Bool.eq_false_iff.mpr hle
        simp only [hle, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hix, hjx, hiy, hjy, hrowok⟩ := hrows (i, j, cx, cy, bval) (getRow_mem rows eIdx _ hrow)
        have hlv : (0 : ℝ) ≤ (lv : ℝ) := by simpa using intLe_false hlef
        have hih := accumEdges_sound hrows rest h
        have h1 : dotVec (res.addAt (2 * i) (lv * cx)) Z = dotVec res Z + (lv : ℝ) * (cx : ℝ) * Z ⟨2 * i, hix⟩ := by
          have := dotVec_addAt res (2 * i) hix (lv * cx) Z
          push_cast at this; exact this
        have h2 : dotVec ((res.addAt (2 * i) (lv * cx)).addAt (2 * j) (lv * cx).neg) Z =
            dotVec (res.addAt (2 * i) (lv * cx)) Z - (lv : ℝ) * (cx : ℝ) * Z ⟨2 * j, hjx⟩ := by
          have := dotVec_addAt (res.addAt (2 * i) (lv * cx)) (2 * j) hjx (lv * cx).neg Z
          change _ = _ + (Int.neg (Int.mul lv cx) : ℝ) * _ at this
          rw [intNeg_cast, intMul_cast] at this
          linarith only [this]
        have h3 : dotVec (((res.addAt (2 * i) (lv * cx)).addAt (2 * j) (lv * cx).neg).addAt (2 * i + 1) (lv * cy)) Z =
            dotVec ((res.addAt (2 * i) (lv * cx)).addAt (2 * j) (lv * cx).neg) Z + (lv : ℝ) * (cy : ℝ) * Z ⟨2 * i + 1, hiy⟩ := by
          have := dotVec_addAt ((res.addAt (2 * i) (lv * cx)).addAt (2 * j) (lv * cx).neg) (2 * i + 1) hiy (lv * cy) Z
          push_cast at this; exact this
        have h4 : dotVec ((((res.addAt (2 * i) (lv * cx)).addAt (2 * j) (lv * cx).neg).addAt (2 * i + 1) (lv * cy)).addAt (2 * j + 1) (lv * cy).neg) Z =
            dotVec (((res.addAt (2 * i) (lv * cx)).addAt (2 * j) (lv * cx).neg).addAt (2 * i + 1) (lv * cy)) Z - (lv : ℝ) * (cy : ℝ) * Z ⟨2 * j + 1, hjy⟩ := by
          have := dotVec_addAt (((res.addAt (2 * i) (lv * cx)).addAt (2 * j) (lv * cx).neg).addAt (2 * i + 1) (lv * cy)) (2 * j + 1) hjy (lv * cy).neg Z
          change _ = _ + (Int.neg (Int.mul lv cy) : ℝ) * _ at this
          rw [intNeg_cast, intMul_cast] at this
          linarith only [this]
        have hcast : ((accB + lv * bval : Int) : ℝ) = (accB : ℝ) + (lv : ℝ) * (bval : ℝ) := by
          push_cast; rfl
        have hmul : (lv : ℝ) * ((cx : ℝ) * (Z ⟨2 * j, hjx⟩ - Z ⟨2 * i, hix⟩) +
            (cy : ℝ) * (Z ⟨2 * j + 1, hjy⟩ - Z ⟨2 * i + 1, hiy⟩)) ≤ (lv : ℝ) * (bval : ℝ) :=
          mul_le_mul_of_nonneg_left hrowok hlv
        change dotVec res Z + (accB : ℝ) ≤ dotVec res' Z + (accB' : ℝ)
        linarith only [hih, h1, h2, h3, h4, hcast, hmul]

private def evalDot (lo hi res : Vec24) (accB : Int) : Int :=
  Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (accB) (Int.mul res.c0 (if intNonNeg res.c0 then hi.c0 else lo.c0))) (Int.mul res.c1 (if intNonNeg res.c1 then hi.c1 else lo.c1))) (Int.mul res.c2 (if intNonNeg res.c2 then hi.c2 else lo.c2))) (Int.mul res.c3 (if intNonNeg res.c3 then hi.c3 else lo.c3))) (Int.mul res.c4 (if intNonNeg res.c4 then hi.c4 else lo.c4))) (Int.mul res.c5 (if intNonNeg res.c5 then hi.c5 else lo.c5))) (Int.mul res.c6 (if intNonNeg res.c6 then hi.c6 else lo.c6))) (Int.mul res.c7 (if intNonNeg res.c7 then hi.c7 else lo.c7))) (Int.mul res.c8 (if intNonNeg res.c8 then hi.c8 else lo.c8))) (Int.mul res.c9 (if intNonNeg res.c9 then hi.c9 else lo.c9))) (Int.mul res.c10 (if intNonNeg res.c10 then hi.c10 else lo.c10))) (Int.mul res.c11 (if intNonNeg res.c11 then hi.c11 else lo.c11))) (Int.mul res.c12 (if intNonNeg res.c12 then hi.c12 else lo.c12))) (Int.mul res.c13 (if intNonNeg res.c13 then hi.c13 else lo.c13))) (Int.mul res.c14 (if intNonNeg res.c14 then hi.c14 else lo.c14))) (Int.mul res.c15 (if intNonNeg res.c15 then hi.c15 else lo.c15))) (Int.mul res.c16 (if intNonNeg res.c16 then hi.c16 else lo.c16))) (Int.mul res.c17 (if intNonNeg res.c17 then hi.c17 else lo.c17))) (Int.mul res.c18 (if intNonNeg res.c18 then hi.c18 else lo.c18))) (Int.mul res.c19 (if intNonNeg res.c19 then hi.c19 else lo.c19))) (Int.mul res.c20 (if intNonNeg res.c20 then hi.c20 else lo.c20))) (Int.mul res.c21 (if intNonNeg res.c21 then hi.c21 else lo.c21))) (Int.mul res.c22 (if intNonNeg res.c22 then hi.c22 else lo.c22))) (Int.mul res.c23 (if intNonNeg res.c23 then hi.c23 else lo.c23))

private lemma int_mul_bound (r loI hiI : Int) (z : ℝ)
    (hl : (loI : ℝ) ≤ z) (hh : z ≤ (hiI : ℝ)) :
    (r : ℝ) * z ≤ (Int.mul r (if intNonNeg r then hiI else loI) : ℝ) := by
  rw [intMul_cast]
  cases hr : intNonNeg r
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hr0 : (r : ℝ) ≤ 0 := intNonNeg_false hr
    nlinarith only [mul_nonneg (neg_nonneg.mpr hr0) (sub_nonneg.mpr hl)]
  · simp only [↓reduceIte]
    have hr0 : 0 ≤ (r : ℝ) := intNonNeg_sound hr
    exact mul_le_mul_of_nonneg_left hh hr0

private lemma evalDot_sound {Z : Fin 24 → ℝ} {lo hi res : Vec24} (accB : Int)
    (hlo : LoValid lo Z) (hhi : HiValid hi Z) :
    dotVec res Z + (accB : ℝ) ≤ (evalDot lo hi res accB : ℝ) := by
  rcases hlo with ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21, hl22, hl23⟩
  rcases hhi with ⟨hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7, hh8, hh9, hh10, hh11, hh12, hh13, hh14, hh15, hh16, hh17, hh18, hh19, hh20, hh21, hh22, hh23⟩
  have b0 := int_mul_bound res.c0 lo.c0 hi.c0 (Z 0) hl0 hh0
  have b1 := int_mul_bound res.c1 lo.c1 hi.c1 (Z 1) hl1 hh1
  have b2 := int_mul_bound res.c2 lo.c2 hi.c2 (Z 2) hl2 hh2
  have b3 := int_mul_bound res.c3 lo.c3 hi.c3 (Z 3) hl3 hh3
  have b4 := int_mul_bound res.c4 lo.c4 hi.c4 (Z 4) hl4 hh4
  have b5 := int_mul_bound res.c5 lo.c5 hi.c5 (Z 5) hl5 hh5
  have b6 := int_mul_bound res.c6 lo.c6 hi.c6 (Z 6) hl6 hh6
  have b7 := int_mul_bound res.c7 lo.c7 hi.c7 (Z 7) hl7 hh7
  have b8 := int_mul_bound res.c8 lo.c8 hi.c8 (Z 8) hl8 hh8
  have b9 := int_mul_bound res.c9 lo.c9 hi.c9 (Z 9) hl9 hh9
  have b10 := int_mul_bound res.c10 lo.c10 hi.c10 (Z 10) hl10 hh10
  have b11 := int_mul_bound res.c11 lo.c11 hi.c11 (Z 11) hl11 hh11
  have b12 := int_mul_bound res.c12 lo.c12 hi.c12 (Z 12) hl12 hh12
  have b13 := int_mul_bound res.c13 lo.c13 hi.c13 (Z 13) hl13 hh13
  have b14 := int_mul_bound res.c14 lo.c14 hi.c14 (Z 14) hl14 hh14
  have b15 := int_mul_bound res.c15 lo.c15 hi.c15 (Z 15) hl15 hh15
  have b16 := int_mul_bound res.c16 lo.c16 hi.c16 (Z 16) hl16 hh16
  have b17 := int_mul_bound res.c17 lo.c17 hi.c17 (Z 17) hl17 hh17
  have b18 := int_mul_bound res.c18 lo.c18 hi.c18 (Z 18) hl18 hh18
  have b19 := int_mul_bound res.c19 lo.c19 hi.c19 (Z 19) hl19 hh19
  have b20 := int_mul_bound res.c20 lo.c20 hi.c20 (Z 20) hl20 hh20
  have b21 := int_mul_bound res.c21 lo.c21 hi.c21 (Z 21) hl21 hh21
  have b22 := int_mul_bound res.c22 lo.c22 hi.c22 (Z 22) hl22 hh22
  have b23 := int_mul_bound res.c23 lo.c23 hi.c23 (Z 23) hl23 hh23
  simp only [intMul_cast] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23
  push_cast at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23
  dsimp [evalDot, dotVec]
  push_cast
  linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23]

private def checkUpdate (lo hi nlo nhi : Vec24) (rows : List (Nat × Nat × Int × Int × Int))
    (u : Nat × Bool × Nat × List (Nat × Int)) : Option (Vec24 × Vec24) :=
  let (t, sg, cNew, sp) := u
  if Nat.blt t 24 then
    let res0 := zeroVec.addAt t (if sg then 8000000 else -8000000)
    match accumEdges rows sp res0 0 with
    | none => none
    | some (res, accB) =>
      let num := evalDot lo hi res accB
      let bound : Int := Int.mul 8000000 (Int.ofNat cNew)
      if intLe num bound then
        if sg then some (nlo, nhi.minAt t (Int.ofNat cNew))
        else some (nlo.maxAt t (Int.neg (Int.ofNat cNew)), nhi)
      else none
  else none

private lemma checkUpdate_sound {Z : Fin 24 → ℝ} {rows : List (Nat × Nat × Int × Int × Int)}
    (hrows : ∀ r ∈ rows, RowOk Z r)
    {lo hi nlo nhi nlo' nhi' : Vec24}
    (hlo : LoValid lo Z) (hhi : HiValid hi Z)
    (hnlo : LoValid nlo Z) (hnhi : HiValid nhi Z)
    (u : Nat × Bool × Nat × List (Nat × Int))
    (h : checkUpdate lo hi nlo nhi rows u = some (nlo', nhi')) :
    LoValid nlo' Z ∧ HiValid nhi' Z := by
  rcases u with ⟨t, sg, cNew, sp⟩
  dsimp [checkUpdate] at h
  by_cases hlt : Nat.blt t 24 = true
  · have ht24 : t < 24 := Nat.blt_eq.mp hlt
    simp only [hlt, ↓reduceIte] at h
    cases hacc : accumEdges rows sp (zeroVec.addAt t (if sg then 8000000 else -8000000)) 0 with
    | none => simp [hacc] at h
    | some p =>
      rw [hacc] at h
      rcases p with ⟨res, accB⟩
      dsimp at h
      by_cases hle : intLe (evalDot lo hi res accB) (8000000 * (cNew : Int)) = true
      · simp only [hle, ↓reduceIte] at h
        have hacc_ineq := accumEdges_sound hrows sp hacc
        have hev := evalDot_sound (res := res) accB hlo hhi
        have hdz := dotVec_addAt zeroVec t ht24 (if sg then 8000000 else -8000000) Z
        rw [dotVec_zero] at hdz
        have hnum : (evalDot lo hi res accB : ℝ) ≤ 8000000 * ((cNew : Nat) : ℝ) := by
          have h1 := intLe_sound hle
          push_cast at h1
          exact h1
        cases sg
        · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          dsimp at hdz
          simp only [Bool.false_eq_true, ↓reduceIte] at hacc_ineq
          have hZge : ((Int.neg (Int.ofNat cNew) : Int) : ℝ) ≤ Z ⟨t, ht24⟩ := by
            rw [intNeg_cast]
            change -(↑(↑cNew : ℤ) : ℝ) ≤ _
            rw [Int.cast_natCast]
            have hbnd := hacc_ineq.trans (hev.trans hnum)
            rw [hdz] at hbnd
            norm_num at hbnd
            linarith only [hbnd]
          exact ⟨hnlo.maxAt ht24 hZge, hnhi⟩
        · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          dsimp at hdz
          simp only [↓reduceIte] at hacc_ineq
          have hZle : Z ⟨t, ht24⟩ ≤ ((Int.ofNat cNew : Int) : ℝ) := by
            change _ ≤ (↑(↑cNew : ℤ) : ℝ)
            rw [Int.cast_natCast]
            have hbnd := hacc_ineq.trans (hev.trans hnum)
            rw [hdz] at hbnd
            norm_num at hbnd
            linarith only [hbnd]
          exact ⟨hnlo, hnhi.minAt ht24 hZle⟩
      · simp [hle] at h
  · simp [hlt] at h

private def checkRound (lo hi : Vec24)
    (us : List (Nat × Bool × Nat × List (Nat × Int))) : Option (Vec24 × Vec24) :=
  let rows := edgesList.map (mkEdgeRow lo hi)
  let rec go (nlo nhi : Vec24) : List (Nat × Bool × Nat × List (Nat × Int)) → Option (Vec24 × Vec24)
    | [] => some (nlo, nhi)
    | u :: rest =>
      match checkUpdate lo hi nlo nhi rows u with
      | none => none
      | some (nlo', nhi') => go nlo' nhi' rest
  go lo hi us

private lemma checkRound_sound {vx vy : Fin 12 → ℝ} {Z : Fin 24 → ℝ} {M : ℝ}
    (hM0 : 0 < M) (hM4 : M ≤ 1 / 4)
    (hZx : ∀ i : Fin 12, Z ⟨2 * i.val, by omega⟩ = 1000 * vx i / M)
    (hZy : ∀ i : Fin 12, Z ⟨2 * i.val + 1, by omega⟩ = 1000 * vy i / M)
    (hp : ∀ i j : Fin 12, i ≠ j →
      34 < (((node j).1 : ℝ) + vx j - ((node i).1 + vx i)) ^ 2 +
           (((node j).2 : ℝ) + vy j - ((node i).2 + vy i)) ^ 2)
    {lo hi lo' hi' : Vec24} (hlo : LoValid lo Z) (hhi : HiValid hi Z)
    (us : List (Nat × Bool × Nat × List (Nat × Int)))
    (h : checkRound lo hi us = some (lo', hi')) :
    LoValid lo' Z ∧ HiValid hi' Z := by
  have hrows : ∀ r ∈ edgesList.map (mkEdgeRow lo hi), RowOk Z r := by
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    exact mkEdgeRow_sound hM0 hM4 hZx hZy hp hlo hhi he
  have hgo : ∀ (xs : List (Nat × Bool × Nat × List (Nat × Int))) (a b : Vec24),
      LoValid a Z → HiValid b Z → checkRound.go lo hi (edgesList.map (mkEdgeRow lo hi)) a b xs = some (lo', hi') →
      LoValid lo' Z ∧ HiValid hi' Z := by
    intro xs
    induction xs with
    | nil =>
      intro a b ha hb hg
      simp only [checkRound.go, Option.some.injEq, Prod.mk.injEq] at hg
      rcases hg with ⟨rfl, rfl⟩
      exact ⟨ha, hb⟩
    | cons u rest ih =>
      intro a b ha hb hg
      dsimp [checkRound.go] at hg
      cases hu : checkUpdate lo hi a b (edgesList.map (mkEdgeRow lo hi)) u with
      | none => simp [hu] at hg
      | some p =>
        rw [hu] at hg
        obtain ⟨hp1, hp2⟩ := checkUpdate_sound hrows hlo hhi ha hb u hu
        exact ih p.1 p.2 hp1 hp2 hg
  exact hgo us lo hi hlo hhi h

private def localCert : List (List (Nat × Bool × Nat × List (Nat × Int))) :=
[
  [(2, true, 693, [(9, 205)]), (2, false, 763, [(0, 7), (4, 2), (5, 2), (6, 3), (10, 200), (11, 198), (12, 198), (13, 196), (14, 203)]), (4, true, 777, [(1, 98), (2, 100), (3, 100), (4, 101), (5, 103), (6, 99), (7, 98), (8, 100), (9, 105), (10, 102), (12, 1), (14, 3)]), (4, false, 365, [(0, 105), (4, 1), (5, 1), (6, 1), (11, 100), (12, 100), (13, 99), (14, 103)]), (5, false, 816, [(0, 176), (9, 176), (10, 172)]), (8, true, 766, [(0, 4), (4, 1), (5, 1), (6, 1), (9, 106), (10, 103), (11, 103), (12, 103), (13, 101), (14, 105)]), (9, true, 768, [(4, 3), (5, 3), (6, 4), (12, 333), (13, 329), (14, 341)]), (10, true, 777, [(2, 103), (8, 103)]), (10, false, 645, [(0, 103), (1, 100), (6, 101), (7, 100), (9, 1), (10, 1), (12, 1)]), (11, true, 782, [(2, 169), (3, 168), (4, 170), (5, 174), (6, 167), (7, 165), (12, 2), (14, 6)]), (11, false, 890, [(0, 170), (1, 165), (8, 169), (9, 1), (10, 1)]), (12, true, 645, [(2, 1), (4, 1), (5, 1), (7, 100), (8, 101), (13, 100), (14, 103)]), (12, false, 777, [(6, 103), (12, 103)]), (13, true, 890, [(4, 1), (5, 1), (6, 169), (13, 165), (14, 170)]), (13, false, 782, [(0, 6), (2, 2), (7, 165), (8, 167), (9, 174), (10, 170), (11, 168), (12, 169)]), (14, false, 766, [(0, 105), (1, 101), (2, 103), (3, 103), (4, 103), (5, 106), (8, 1), (9, 1), (10, 1), (14, 4)]), (15, false, 768, [(0, 341), (1, 329), (2, 333), (8, 4), (9, 3), (10, 3)]), (18, true, 365, [(0, 103), (1, 99), (2, 100), (3, 100), (8, 1), (9, 1), (10, 1), (14, 105)]), (18, false, 777, [(0, 3), (2, 1), (4, 102), (5, 105), (6, 100), (7, 98), (8, 99), (9, 103), (10, 101), (11, 100), (12, 100), (13, 98)]), (19, true, 816, [(4, 172), (5, 176), (14, 176)]), (20, true, 763, [(0, 203), (1, 196), (2, 198), (3, 198), (4, 200), (8, 3), (9, 2), (10, 2), (14, 7)]), (20, false, 693, [(5, 205)])],
  [(0, true, 905, [(0, 203), (1, 197), (2, 196), (8, 4), (9, 4), (10, 4)]), (2, true, 675, [(9, 205)]), (2, false, 489, [(0, 4), (1, 3), (2, 3), (3, 3), (4, 4), (5, 4), (6, 4), (10, 202), (11, 200), (12, 194), (13, 195), (14, 198)]), (3, true, 994, [(0, 3), (1, 2), (2, 2), (3, 2), (4, 4), (5, 4), (6, 3), (9, 174), (10, 172), (11, 170), (12, 165), (13, 166), (14, 169)]), (4, true, 522, [(1, 100), (2, 100), (3, 100), (4, 101), (5, 102), (6, 98), (7, 96), (8, 100), (9, 104), (10, 103), (11, 1), (12, 1), (14, 1)]), (4, false, 240, [(0, 103), (1, 1), (2, 1), (3, 1), (4, 2), (5, 2), (6, 2), (11, 100), (12, 97), (13, 98), (14, 99)]), (5, false, 711, [(0, 173), (9, 174), (10, 172)]), (6, false, 757, [(0, 100), (1, 98), (2, 98), (3, 102), (4, 103), (5, 105), (6, 101), (7, 96), (8, 101), (9, 105), (10, 103), (11, 102), (12, 98), (13, 98), (14, 100)]), (7, false, 973, [(0, 7), (1, 4), (2, 4), (3, 5), (4, 7), (5, 7), (6, 7), (9, 348), (10, 344), (11, 340), (12, 330), (13, 332), (14, 337)]), (8, true, 601, [(0, 2), (1, 1), (2, 1), (3, 1), (4, 2), (5, 2), (6, 2), (9, 105), (10, 104), (11, 103), (12, 100), (13, 101), (14, 102)]), (9, true, 510, [(0, 5), (1, 4), (2, 4), (3, 5), (4, 7), (5, 7), (6, 7), (12, 329), (13, 330), (14, 335)]), (10, true, 725, [(0, 1), (2, 102), (3, 1), (4, 2), (5, 2), (6, 2), (8, 104), (9, 108), (10, 106), (11, 105), (12, 102), (13, 103), (14, 104)]), (10, false, 513, [(0, 203), (1, 199), (2, 98), (3, 101), (4, 102), (5, 103), (6, 99), (7, 97), (9, 1), (10, 1), (12, 1), (14, 1)]), (11, true, 523, [(2, 167), (3, 171), (4, 173), (5, 175), (6, 168), (7, 164), (8, 2), (9, 2), (10, 2), (11, 2), (12, 2), (14, 1)]), (11, false, 756, [(0, 172), (1, 169), (2, 2), (3, 2), (4, 4), (5, 4), (6, 4), (8, 170), (9, 177), (10, 175), (11, 172), (12, 166), (13, 167), (14, 170)]), (12, true, 513, [(0, 1), (2, 1), (4, 1), (5, 1), (7, 97), (8, 99), (9, 103), (10, 102), (11, 101), (12, 98), (13, 199), (14, 203)]), (12, false, 725, [(0, 104), (1, 103), (2, 102), (3, 105), (4, 106), (5, 108), (6, 104), (8, 2), (9, 2), (10, 2), (11, 1), (12, 102), (14, 1)]), (13, true, 756, [(0, 170), (1, 167), (2, 166), (3, 172), (4, 175), (5, 177), (6, 170), (8, 4), (9, 4), (10, 4), (11, 2), (12, 2), (13, 169), (14, 172)]), (13, false, 523, [(0, 1), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (7, 164), (8, 168), (9, 175), (10, 173), (11, 171), (12, 167)]), (14, false, 601, [(0, 102), (1, 101), (2, 100), (3, 103), (4, 104), (5, 105), (8, 2), (9, 2), (10, 2), (11, 1), (12, 1), (13, 1), (14, 2)]), (15, false, 510, [(0, 335), (1, 330), (2, 329), (8, 7), (9, 7), (10, 7), (11, 5), (12, 4), (13, 4), (14, 5)]), (16, true, 757, [(0, 100), (1, 98), (2, 98), (3, 102), (4, 103), (5, 105), (6, 101), (7, 96), (8, 101), (9, 105), (10, 103), (11, 102), (12, 98), (13, 98), (14, 100)]), (17, true, 973, [(0, 337), (1, 332), (2, 330), (3, 340), (4, 344), (5, 348), (8, 7), (9, 7), (10, 7), (11, 5), (12, 4), (13, 4), (14, 7)]), (18, true, 240, [(0, 99), (1, 98), (2, 97), (3, 100), (8, 2), (9, 2), (10, 2), (11, 1), (12, 1), (13, 1), (14, 103)]), (18, false, 522, [(0, 1), (2, 1), (3, 1), (4, 103), (5, 104), (6, 100), (7, 96), (8, 98), (9, 102), (10, 101), (11, 100), (12, 100), (13, 100)]), (19, true, 711, [(4, 172), (5, 174), (14, 173)]), (20, true, 489, [(0, 198), (1, 195), (2, 194), (3, 200), (4, 202), (8, 4), (9, 4), (10, 4), (11, 3), (12, 3), (13, 3), (14, 4)]), (20, false, 675, [(5, 205)]), (21, false, 994, [(0, 169), (1, 166), (2, 165), (3, 170), (4, 172), (5, 174), (8, 3), (9, 4), (10, 4), (11, 2), (12, 2), (13, 2), (14, 3)]), (22, false, 905, [(4, 4), (5, 4), (6, 4), (12, 196), (13, 197), (14, 203)])],
  [(0, true, 837, [(0, 203), (1, 201), (2, 198), (8, 7), (9, 7), (10, 7), (11, 8), (12, 7), (13, 7), (14, 7)]), (2, true, 659, [(9, 205)]), (2, false, 356, [(0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7), (10, 200), (11, 201), (12, 189), (13, 192), (14, 194)]), (3, true, 868, [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (6, 6), (9, 175), (10, 171), (11, 172), (12, 161), (13, 164), (14, 166)]), (4, true, 384, [(1, 100), (2, 98), (3, 98), (4, 97), (5, 99), (6, 96), (7, 93), (8, 100), (9, 103), (10, 101)]), (4, false, 184, [(0, 105), (1, 3), (2, 3), (3, 4), (4, 3), (5, 3), (6, 3), (11, 101), (12, 95), (13, 97), (14, 98)]), (5, true, 876, [(1, 171), (2, 168), (3, 7), (4, 6), (5, 6), (6, 6), (8, 6), (9, 6), (10, 6), (11, 178), (12, 167), (13, 170), (14, 172)]), (5, false, 670, [(0, 173), (9, 174), (10, 171)]), (6, false, 539, [(0, 99), (1, 98), (2, 96), (3, 103), (4, 102), (5, 104), (6, 101), (7, 94), (8, 101), (9, 104), (10, 102), (11, 103), (12, 96), (13, 98), (14, 99)]), (7, false, 720, [(0, 12), (1, 12), (2, 12), (3, 12), (4, 11), (5, 11), (6, 11), (9, 347), (10, 340), (11, 341), (12, 321), (13, 326), (14, 330)]), (8, true, 539, [(0, 4), (1, 4), (2, 4), (3, 4), (4, 3), (5, 4), (6, 3), (9, 106), (10, 104), (11, 105), (12, 98), (13, 100), (14, 101)]), (9, true, 371, [(0, 12), (1, 12), (2, 12), (3, 12), (4, 11), (5, 12), (6, 11), (12, 324), (13, 329), (14, 333)]), (10, true, 601, [(2, 100), (3, 4), (4, 4), (5, 4), (6, 4), (8, 104), (9, 108), (10, 105), (11, 106), (12, 99), (13, 101), (14, 102)]), (10, false, 353, [(0, 198), (1, 196), (2, 93), (3, 99), (4, 98), (5, 100), (6, 97), (7, 94), (11, 1), (12, 1)]), (11, true, 389, [(2, 165), (3, 168), (4, 167), (5, 171), (6, 166), (7, 161)]), (11, false, 561, [(0, 176), (1, 174), (2, 6), (3, 6), (4, 6), (5, 6), (6, 6), (8, 172), (9, 177), (10, 173), (11, 174), (12, 164), (13, 166), (14, 168)]), (12, true, 353, [(2, 1), (3, 1), (7, 94), (8, 97), (9, 100), (10, 98), (11, 99), (12, 93), (13, 196), (14, 198)]), (12, false, 601, [(0, 102), (1, 101), (2, 99), (3, 106), (4, 105), (5, 108), (6, 104), (8, 4), (9, 4), (10, 4), (11, 4), (12, 100)]), (13, true, 561, [(0, 168), (1, 166), (2, 164), (3, 174), (4, 173), (5, 177), (6, 172), (8, 6), (9, 6), (10, 6), (11, 6), (12, 6), (13, 174), (14, 176)]), (13, false, 389, [(7, 161), (8, 166), (9, 171), (10, 167), (11, 168), (12, 165)]), (14, false, 539, [(0, 101), (1, 100), (2, 98), (3, 105), (4, 104), (5, 106), (8, 3), (9, 4), (10, 3), (11, 4), (12, 4), (13, 4), (14, 4)]), (15, false, 371, [(0, 333), (1, 329), (2, 324), (8, 11), (9, 12), (10, 11), (11, 12), (12, 12), (13, 12), (14, 12)]), (16, true, 539, [(0, 99), (1, 98), (2, 96), (3, 103), (4, 102), (5, 104), (6, 101), (7, 94), (8, 101), (9, 104), (10, 102), (11, 103), (12, 96), (13, 98), (14, 99)]), (17, true, 720, [(0, 330), (1, 326), (2, 321), (3, 341), (4, 340), (5, 347), (8, 11), (9, 11), (10, 11), (11, 12), (12, 12), (13, 12), (14, 12)]), (18, true, 184, [(0, 98), (1, 97), (2, 95), (3, 101), (8, 3), (9, 3), (10, 3), (11, 4), (12, 3), (13, 3), (14, 105)]), (18, false, 384, [(4, 101), (5, 103), (6, 100), (7, 93), (8, 96), (9, 99), (10, 97), (11, 98), (12, 98), (13, 100)]), (19, true, 670, [(4, 171), (5, 174), (14, 173)]), (19, false, 876, [(0, 172), (1, 170), (2, 167), (3, 178), (4, 6), (5, 6), (6, 6), (8, 6), (9, 6), (10, 6), (11, 7), (12, 168), (13, 171)]), (20, true, 356, [(0, 194), (1, 192), (2, 189), (3, 201), (4, 200), (8, 7), (9, 7), (10, 7), (11, 7), (12, 7), (13, 7), (14, 7)]), (20, false, 659, [(5, 205)]), (21, false, 868, [(0, 166), (1, 164), (2, 161), (3, 172), (4, 171), (5, 175), (8, 6), (9, 6), (10, 6), (11, 6), (12, 6), (13, 6), (14, 6)]), (22, false, 837, [(0, 7), (1, 7), (2, 7), (3, 8), (4, 7), (5, 7), (6, 7), (12, 198), (13, 201), (14, 203)])],
  [(0, true, 769, [(0, 203), (1, 199), (2, 196), (3, 210), (4, 208), (5, 213), (6, 212), (7, 199), (8, 212), (9, 213), (10, 208), (11, 210), (12, 196), (13, 199), (14, 203)]), (2, true, 487, [(0, 188), (1, 185), (2, 182), (3, 195), (4, 193), (5, 198), (6, 197), (7, 190), (8, 203), (9, 204)]), (2, false, 259, [(0, 7), (1, 6), (2, 6), (3, 6), (4, 6), (5, 7), (6, 7), (10, 199), (11, 201), (12, 188), (13, 191), (14, 194)]), (3, true, 629, [(0, 165), (1, 162), (2, 159), (3, 171), (4, 169), (5, 173), (6, 172), (7, 161), (8, 172), (9, 173), (10, 169), (11, 171), (12, 159), (13, 162), (14, 165)]), (4, true, 281, [(1, 99), (2, 98), (3, 105), (4, 104), (5, 106), (6, 106), (7, 102), (8, 109), (9, 109), (10, 107), (11, 7), (12, 6), (13, 6), (14, 7)]), (4, false, 131, [(0, 104), (1, 3), (2, 3), (3, 3), (4, 3), (5, 3), (6, 3), (11, 101), (12, 95), (13, 96), (14, 98)]), (5, true, 773, [(1, 170), (2, 167), (3, 179), (4, 178), (5, 182), (6, 181), (7, 164), (8, 175), (9, 176), (10, 172), (11, 346), (12, 323), (13, 327), (14, 334)]), (5, false, 499, [(0, 334), (1, 158), (2, 155), (3, 166), (4, 165), (5, 169), (6, 168), (7, 162), (8, 173), (9, 174), (10, 170)]), (6, false, 380, [(0, 97), (1, 96), (2, 94), (3, 101), (4, 100), (5, 102), (6, 102), (7, 95), (8, 102), (9, 102), (10, 100), (11, 101), (12, 94), (13, 96), (14, 97)]), (7, true, 725, [(0, 314), (1, 309), (2, 305), (3, 326), (4, 323), (5, 331), (6, 329), (7, 318), (8, 340), (14, 1)]), (7, false, 512, [(0, 11), (1, 10), (2, 10), (3, 11), (4, 11), (5, 11), (6, 11), (9, 342), (10, 334), (11, 337), (12, 315), (13, 319), (14, 325)]), (8, true, 389, [(0, 101), (1, 99), (2, 98), (3, 105), (4, 104), (5, 106), (6, 106), (7, 99), (8, 106), (9, 106), (10, 104), (11, 105), (12, 98), (13, 99), (14, 101)]), (9, true, 257, [(0, 11), (1, 10), (2, 10), (3, 11), (4, 11), (5, 11), (6, 11), (12, 323), (13, 327), (14, 333)]), (10, true, 509, [(2, 99), (3, 106), (4, 105), (5, 108), (6, 107), (7, 97), (8, 205), (9, 206), (10, 201), (11, 203), (12, 190), (13, 192), (14, 196)]), (10, false, 244, [(0, 196), (1, 193), (2, 91), (3, 97), (4, 96), (5, 98), (6, 98), (7, 95)]), (11, true, 283, [(2, 165), (3, 164), (4, 163), (5, 166), (6, 165), (7, 160)]), (11, false, 391, [(0, 176), (1, 173), (2, 5), (3, 6), (4, 6), (5, 6), (6, 6), (8, 172), (9, 173), (10, 169), (11, 170), (12, 159), (13, 161), (14, 164)]), (12, true, 244, [(7, 95), (8, 98), (9, 98), (10, 96), (11, 97), (12, 91), (13, 193), (14, 196)]), (12, false, 509, [(0, 196), (1, 192), (2, 190), (3, 203), (4, 201), (5, 206), (6, 205), (7, 97), (8, 107), (9, 108), (10, 105), (11, 106), (12, 99)]), (13, true, 391, [(0, 164), (1, 161), (2, 159), (3, 170), (4, 169), (5, 173), (6, 172), (8, 6), (9, 6), (10, 6), (11, 6), (12, 5), (13, 173), (14, 176)]), (13, false, 283, [(7, 160), (8, 165), (9, 166), (10, 163), (11, 164), (12, 165)]), (14, false, 389, [(0, 101), (1, 99), (2, 98), (3, 105), (4, 104), (5, 106), (6, 106), (7, 99), (8, 106), (9, 106), (10, 104), (11, 105), (12, 98), (13, 99), (14, 101)]), (15, false, 257, [(0, 333), (1, 327), (2, 323), (8, 11), (9, 11), (10, 11), (11, 11), (12, 10), (13, 10), (14, 11)]), (16, true, 380, [(0, 97), (1, 96), (2, 94), (3, 101), (4, 100), (5, 102), (6, 102), (7, 95), (8, 102), (9, 102), (10, 100), (11, 101), (12, 94), (13, 96), (14, 97)]), (17, true, 512, [(0, 325), (1, 319), (2, 315), (3, 337), (4, 334), (5, 342), (8, 11), (9, 11), (10, 11), (11, 11), (12, 10), (13, 10), (14, 11)]), (17, false, 725, [(0, 1), (6, 340), (7, 318), (8, 329), (9, 331), (10, 323), (11, 326), (12, 305), (13, 309), (14, 314)]), (18, true, 131, [(0, 98), (1, 96), (2, 95), (3, 101), (8, 3), (9, 3), (10, 3), (11, 3), (12, 3), (13, 3), (14, 104)]), (18, false, 281, [(0, 7), (1, 6), (2, 6), (3, 7), (4, 107), (5, 109), (6, 109), (7, 102), (8, 106), (9, 106), (10, 104), (11, 105), (12, 98), (13, 99)]), (19, true, 499, [(4, 170), (5, 174), (6, 173), (7, 162), (8, 168), (9, 169), (10, 165), (11, 166), (12, 155), (13, 158), (14, 334)]), (19, false, 773, [(0, 334), (1, 327), (2, 323), (3, 346), (4, 172), (5, 176), (6, 175), (7, 164), (8, 181), (9, 182), (10, 178), (11, 179), (12, 167), (13, 170)]), (20, true, 259, [(0, 194), (1, 191), (2, 188), (3, 201), (4, 199), (8, 7), (9, 7), (10, 6), (11, 6), (12, 6), (13, 6), (14, 7)]), (20, false, 487, [(5, 204), (6, 203), (7, 190), (8, 197), (9, 198), (10, 193), (11, 195), (12, 182), (13, 185), (14, 188)]), (21, false, 629, [(0, 165), (1, 162), (2, 159), (3, 171), (4, 169), (5, 173), (6, 172), (7, 161), (8, 172), (9, 173), (10, 169), (11, 171), (12, 159), (13, 162), (14, 165)]), (22, false, 769, [(0, 203), (1, 199), (2, 196), (3, 210), (4, 208), (5, 213), (6, 212), (7, 199), (8, 212), (9, 213), (10, 208), (11, 210), (12, 196), (13, 199), (14, 203)])],
  [(0, true, 479, [(0, 203), (1, 202), (2, 199), (3, 216), (4, 211), (5, 215), (6, 214), (7, 202), (8, 214), (9, 215), (10, 211), (11, 216), (12, 199), (13, 202), (14, 203)]), (1, true, 800, [(0, 344), (1, 342), (2, 338), (3, 365), (4, 358), (5, 364), (6, 363), (7, 341), (8, 363), (9, 364), (10, 358), (11, 365), (12, 338), (13, 342), (14, 344)]), (2, true, 295, [(0, 190), (1, 187), (2, 184), (3, 199), (4, 196), (5, 199), (6, 198), (7, 193), (8, 205), (9, 206), (10, 2), (11, 3), (12, 3), (13, 2)]), (2, false, 173, [(0, 5), (1, 7), (2, 6), (3, 7), (4, 6), (5, 7), (6, 7), (10, 200), (11, 203), (12, 188), (13, 191), (14, 194)]), (3, true, 375, [(0, 161), (1, 160), (2, 158), (3, 171), (4, 168), (5, 171), (6, 170), (7, 160), (8, 170), (9, 171), (10, 168), (11, 171), (12, 158), (13, 160), (14, 161)]), (4, true, 163, [(1, 100), (2, 99), (3, 107), (4, 105), (5, 107), (6, 106), (7, 103), (8, 109), (9, 110), (10, 108), (11, 8), (12, 8), (13, 8), (14, 7)]), (4, false, 90, [(0, 104), (1, 3), (2, 3), (3, 3), (4, 3), (5, 3), (6, 3), (11, 102), (12, 94), (13, 96), (14, 97)]), (5, true, 478, [(1, 173), (2, 171), (3, 184), (4, 180), (5, 184), (6, 183), (7, 167), (8, 177), (9, 178), (10, 175), (11, 351), (12, 324), (13, 329), (14, 333)]), (5, false, 303, [(0, 333), (1, 158), (2, 156), (3, 169), (4, 166), (5, 169), (6, 168), (7, 163), (8, 173), (9, 174), (10, 171), (11, 2), (12, 2), (13, 2)]), (6, false, 233, [(0, 96), (1, 96), (2, 94), (3, 102), (4, 100), (5, 102), (6, 101), (7, 95), (8, 101), (9, 102), (10, 100), (11, 102), (12, 94), (13, 96), (14, 96)]), (7, true, 438, [(0, 317), (1, 312), (2, 308), (3, 333), (4, 327), (5, 332), (6, 331), (7, 322), (8, 342), (9, 4), (10, 4), (11, 5), (12, 4), (13, 3)]), (7, false, 322, [(0, 8), (1, 11), (2, 11), (3, 12), (4, 11), (5, 11), (6, 11), (9, 339), (10, 333), (11, 340), (12, 314), (13, 319), (14, 324)]), (8, true, 235, [(0, 99), (1, 98), (2, 97), (3, 105), (4, 103), (5, 105), (6, 104), (7, 98), (8, 104), (9, 105), (10, 103), (11, 105), (12, 97), (13, 98), (14, 99)]), (9, true, 166, [(0, 11), (1, 11), (2, 11), (3, 12), (4, 11), (5, 11), (6, 11), (12, 322), (13, 327), (14, 332)]), (9, false, 612, [(0, 321), (1, 319), (2, 315), (3, 341), (4, 335), (5, 341), (6, 339), (7, 331), (8, 351), (9, 352), (10, 346), (11, 353), (12, 5), (13, 3)]), (10, true, 320, [(1, 2), (2, 102), (3, 110), (4, 108), (5, 109), (6, 109), (7, 99), (8, 206), (9, 207), (10, 204), (11, 207), (12, 192), (13, 194), (14, 197)]), (10, false, 158, [(0, 197), (1, 193), (2, 91), (3, 99), (4, 97), (5, 99), (6, 98), (7, 96), (8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1)]), (11, true, 169, [(2, 166), (3, 179), (4, 176), (5, 179), (6, 178), (7, 173), (8, 13), (9, 13), (10, 13), (11, 13), (12, 12), (13, 12), (14, 10)]), (11, false, 247, [(0, 174), (1, 173), (2, 6), (3, 6), (4, 6), (5, 6), (6, 6), (8, 171), (9, 172), (10, 169), (11, 172), (12, 159), (13, 162), (14, 164)]), (12, true, 158, [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 96), (8, 98), (9, 99), (10, 97), (11, 99), (12, 91), (13, 193), (14, 197)]), (12, false, 320, [(0, 197), (1, 194), (2, 192), (3, 207), (4, 204), (5, 207), (6, 206), (7, 99), (8, 109), (9, 109), (10, 108), (11, 110), (12, 102), (13, 2)]), (13, true, 247, [(0, 164), (1, 162), (2, 159), (3, 172), (4, 169), (5, 172), (6, 171), (8, 6), (9, 6), (10, 6), (11, 6), (12, 6), (13, 173), (14, 174)]), (13, false, 169, [(0, 10), (1, 12), (2, 12), (3, 13), (4, 13), (5, 13), (6, 13), (7, 173), (8, 178), (9, 179), (10, 176), (11, 179), (12, 166)]), (14, false, 235, [(0, 99), (1, 98), (2, 97), (3, 105), (4, 103), (5, 105), (6, 104), (7, 98), (8, 104), (9, 105), (10, 103), (11, 105), (12, 97), (13, 98), (14, 99)]), (15, true, 612, [(1, 3), (2, 5), (3, 353), (4, 346), (5, 352), (6, 351), (7, 331), (8, 339), (9, 341), (10, 335), (11, 341), (12, 315), (13, 319), (14, 321)]), (15, false, 166, [(0, 332), (1, 327), (2, 322), (8, 11), (9, 11), (10, 11), (11, 12), (12, 11), (13, 11), (14, 11)]), (16, true, 233, [(0, 96), (1, 96), (2, 94), (3, 102), (4, 100), (5, 102), (6, 101), (7, 95), (8, 101), (9, 102), (10, 100), (11, 102), (12, 94), (13, 96), (14, 96)]), (17, true, 322, [(0, 324), (1, 319), (2, 314), (3, 340), (4, 333), (5, 339), (8, 11), (9, 11), (10, 11), (11, 12), (12, 11), (13, 11), (14, 8)]), (17, false, 438, [(1, 3), (2, 4), (3, 5), (4, 4), (5, 4), (6, 342), (7, 322), (8, 331), (9, 332), (10, 327), (11, 333), (12, 308), (13, 312), (14, 317)]), (18, true, 90, [(0, 97), (1, 96), (2, 94), (3, 102), (8, 3), (9, 3), (10, 3), (11, 3), (12, 3), (13, 3), (14, 104)]), (18, false, 163, [(0, 7), (1, 8), (2, 8), (3, 8), (4, 108), (5, 110), (6, 109), (7, 103), (8, 106), (9, 107), (10, 105), (11, 107), (12, 99), (13, 100)]), (19, true, 303, [(1, 2), (2, 2), (3, 2), (4, 171), (5, 174), (6, 173), (7, 163), (8, 168), (9, 169), (10, 166), (11, 169), (12, 156), (13, 158), (14, 333)]), (19, false, 478, [(0, 333), (1, 329), (2, 324), (3, 351), (4, 175), (5, 178), (6, 177), (7, 167), (8, 183), (9, 184), (10, 180), (11, 184), (12, 171), (13, 173)]), (20, true, 173, [(0, 194), (1, 191), (2, 188), (3, 203), (4, 200), (8, 7), (9, 7), (10, 6), (11, 7), (12, 6), (13, 7), (14, 5)]), (20, false, 295, [(1, 2), (2, 3), (3, 3), (4, 2), (5, 206), (6, 205), (7, 193), (8, 198), (9, 199), (10, 196), (11, 199), (12, 184), (13, 187), (14, 190)]), (21, false, 375, [(0, 161), (1, 160), (2, 158), (3, 171), (4, 168), (5, 171), (6, 170), (7, 160), (8, 170), (9, 171), (10, 168), (11, 171), (12, 158), (13, 160), (14, 161)]), (22, false, 479, [(0, 203), (1, 202), (2, 199), (3, 216), (4, 211), (5, 215), (6, 214), (7, 202), (8, 214), (9, 215), (10, 211), (11, 216), (12, 199), (13, 202), (14, 203)]), (23, false, 800, [(0, 344), (1, 342), (2, 338), (3, 365), (4, 358), (5, 364), (6, 363), (7, 341), (8, 363), (9, 364), (10, 358), (11, 365), (12, 338), (13, 342), (14, 344)])]
]

private def checkLocalGo : Vec24 → Vec24 → List (List (Nat × Bool × Nat × List (Nat × Int))) → Bool
  | lo, hi, [] => (List.finRange 24).all fun k => intLt (-1000) (lo.get k.val) && intLt (hi.get k.val) 1000
  | lo, hi, us :: rest =>
    match checkRound lo hi us with
    | none => false
    | some (lo', hi') => checkLocalGo lo' hi' rest

private def checkLocal : Bool :=
  checkLocalGo initLo initHi localCert

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem local_ok : checkLocal = true := rfl

private theorem checkLocalGo_sound {vx vy : Fin 12 → ℝ} {Z : Fin 24 → ℝ} {M : ℝ}
    (hM0 : 0 < M) (hM4 : M ≤ 1 / 4)
    (hZx : ∀ i : Fin 12, Z ⟨2 * i.val, by omega⟩ = 1000 * vx i / M)
    (hZy : ∀ i : Fin 12, Z ⟨2 * i.val + 1, by omega⟩ = 1000 * vy i / M)
    (hp : ∀ i j : Fin 12, i ≠ j →
      34 < (((node j).1 : ℝ) + vx j - ((node i).1 + vx i)) ^ 2 +
           (((node j).2 : ℝ) + vy j - ((node i).2 + vy i)) ^ 2) :
    ∀ (rnds : List (List (Nat × Bool × Nat × List (Nat × Int)))) (lo hi : Vec24),
      LoValid lo Z → HiValid hi Z → checkLocalGo lo hi rnds = true →
      ∀ k : Fin 24, |Z k| < 1000
  | [], lo, hi, hlo, hhi, hdone, k => by
    dsimp [checkLocalGo] at hdone
    have hk := List.all_eq_true.mp hdone k (List.mem_finRange k)
    simp only [Bool.and_eq_true] at hk
    have hlow := intLt_sound hk.1
    have hhiw := intLt_sound hk.2
    push_cast at hlow hhiw
    have hZl := hlo.get k.val k.isLt
    have hZh := hhi.get k.val k.isLt
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  | us :: rest, lo, hi, hlo, hhi, hdone, k => by
    dsimp [checkLocalGo] at hdone
    cases hr : checkRound lo hi us with
    | none => simp [hr] at hdone
    | some p =>
      rw [hr] at hdone
      obtain ⟨hp1, hp2⟩ := checkRound_sound hM0 hM4 hZx hZy hp hlo hhi us hr
      exact checkLocalGo_sound hM0 hM4 hZx hZy hp rest p.1 p.2 hp1 hp2 hdone k

private theorem local_contra_quarter (x y : Fin 12 → ℝ)
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (hp : ∀ i j, i ≠ j → 34 < (x j - x i) ^ 2 + (y j - y i) ^ 2)
    (hlocal : checkLocal = true)
    (near : ∀ i, |x i - (node i).1| ≤ 1 / 4 ∧ |y i - (node i).2| ≤ 1 / 4) :
    False := by
  classical
  let vx (i : Fin 12) : ℝ := x i - ((node i).1 : ℝ)
  let vy (i : Fin 12) : ℝ := y i - ((node i).2 : ℝ)
  let disp (i : Fin 12) : ℝ := max |vx i| |vy i|
  obtain ⟨k0, _, largest⟩ := Finset.exists_max_image Finset.univ disp Finset.univ_nonempty
  set M : ℝ := disp k0
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (le_max_left ..)
  have hM4 : M ≤ 1 / 4 := max_le (near k0).1 (near k0).2
  rcases hM0.eq_or_lt with hMz | hMpos
  · have hv0 : ∀ i : Fin 12, x i = (node i).1 ∧ y i = (node i).2 := by
      intro i
      have hi : disp i ≤ 0 := hMz ▸ largest i (Finset.mem_univ i)
      have hx0 : |vx i| ≤ 0 := (le_max_left ..).trans hi
      have hy0 : |vy i| ≤ 0 := (le_max_right ..).trans hi
      rw [abs_nonpos_iff] at hx0 hy0
      exact ⟨sub_eq_zero.mp hx0, sub_eq_zero.mp hy0⟩
    have h02 := hp 0 2 (by decide)
    rw [(hv0 0).1, (hv0 0).2, (hv0 2).1, (hv0 2).2] at h02
    norm_num [node] at h02
  · let Z : Fin 24 → ℝ := fun k =>
      if k.val % 2 = 0 then 1000 * vx ⟨k.val / 2, by omega⟩ / M
      else 1000 * vy ⟨k.val / 2, by omega⟩ / M
    have hZx : ∀ i : Fin 12, Z ⟨2 * i.val, by omega⟩ = 1000 * vx i / M := by
      intro i
      have hm : (2 * i.val) % 2 = 0 := by omega
      simp [Z, hm]
    have hZy : ∀ i : Fin 12, Z ⟨2 * i.val + 1, by omega⟩ = 1000 * vy i / M := by
      intro i
      have hd : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin 12) = i := Fin.ext (by dsimp; omega)
      simp [Z, hd]
    have hZ_bound : ∀ k : Fin 24, (-1000 : ℝ) ≤ Z k ∧ Z k ≤ 1000 := by
      intro k
      have hk : disp ⟨k.val / 2, by omega⟩ ≤ M := largest _ (Finset.mem_univ _)
      have hvx : |vx ⟨k.val / 2, by omega⟩| ≤ M := (le_max_left ..).trans hk
      have hvy : |vy ⟨k.val / 2, by omega⟩| ≤ M := (le_max_right ..).trans hk
      dsimp [Z]
      split_ifs
      · rw [abs_le] at hvx
        exact ⟨(le_div_iff₀ hMpos).mpr (by linarith), (div_le_iff₀ hMpos).mpr (by linarith)⟩
      · rw [abs_le] at hvy
        exact ⟨(le_div_iff₀ hMpos).mpr (by linarith), (div_le_iff₀ hMpos).mpr (by linarith)⟩
    have hwall_x0 : ∀ i : Fin 12, (node i).1 = 0 → (0 : ℝ) ≤ Z ⟨2 * i.val, by omega⟩ := by
      intro i hn
      rw [hZx i]
      exact div_nonneg (mul_nonneg (by norm_num) (by simp [vx, hn, (hw i).1])) hMpos.le
    have hwall_y0 : ∀ i : Fin 12, (node i).2 = 0 → (0 : ℝ) ≤ Z ⟨2 * i.val + 1, by omega⟩ := by
      intro i hn
      rw [hZy i]
      exact div_nonneg (mul_nonneg (by norm_num) (by simp [vy, hn, (hw i).2.2.1])) hMpos.le
    have hwall_x15 : ∀ i : Fin 12, (node i).1 = 15 → Z ⟨2 * i.val, by omega⟩ ≤ 0 := by
      intro i hn
      rw [hZx i]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by simp [vx, hn]; linarith [(hw i).2.1])) hMpos.le
    have hwall_y15 : ∀ i : Fin 12, (node i).2 = 15 → Z ⟨2 * i.val + 1, by omega⟩ ≤ 0 := by
      intro i hn
      rw [hZy i]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by simp [vy, hn]; linarith [(hw i).2.2.2])) hMpos.le
    have hLo0 : LoValid initLo Z := by
      dsimp [LoValid, initLo]
      exact ⟨(by simpa using hwall_x0 0 (by decide)), (by simpa using hwall_y0 0 (by decide)), (by simpa using (hZ_bound ⟨2, by decide⟩).1), (by simpa using hwall_y0 1 (by decide)), (by simpa using (hZ_bound ⟨4, by decide⟩).1), (by simpa using (hZ_bound ⟨5, by decide⟩).1), (by simpa using (hZ_bound ⟨6, by decide⟩).1), (by simpa using (hZ_bound ⟨7, by decide⟩).1), (by simpa using hwall_x0 4 (by decide)), (by simpa using (hZ_bound ⟨9, by decide⟩).1), (by simpa using (hZ_bound ⟨10, by decide⟩).1), (by simpa using (hZ_bound ⟨11, by decide⟩).1), (by simpa using (hZ_bound ⟨12, by decide⟩).1), (by simpa using (hZ_bound ⟨13, by decide⟩).1), (by simpa using (hZ_bound ⟨14, by decide⟩).1), (by simpa using (hZ_bound ⟨15, by decide⟩).1), (by simpa using hwall_x0 8 (by decide)), (by simpa using (hZ_bound ⟨17, by decide⟩).1), (by simpa using (hZ_bound ⟨18, by decide⟩).1), (by simpa using (hZ_bound ⟨19, by decide⟩).1), (by simpa using (hZ_bound ⟨20, by decide⟩).1), (by simpa using (hZ_bound ⟨21, by decide⟩).1), (by simpa using (hZ_bound ⟨22, by decide⟩).1), (by simpa using (hZ_bound ⟨23, by decide⟩).1)⟩
    have hHi0 : HiValid initHi Z := by
      dsimp [HiValid, initHi]
      exact ⟨(by simpa using (hZ_bound ⟨0, by decide⟩).2), (by simpa using (hZ_bound ⟨1, by decide⟩).2), (by simpa using (hZ_bound ⟨2, by decide⟩).2), (by simpa using (hZ_bound ⟨3, by decide⟩).2), (by simpa using (hZ_bound ⟨4, by decide⟩).2), (by simpa using (hZ_bound ⟨5, by decide⟩).2), (by simpa using hwall_x15 3 (by decide)), (by simpa using (hZ_bound ⟨7, by decide⟩).2), (by simpa using (hZ_bound ⟨8, by decide⟩).2), (by simpa using (hZ_bound ⟨9, by decide⟩).2), (by simpa using (hZ_bound ⟨10, by decide⟩).2), (by simpa using (hZ_bound ⟨11, by decide⟩).2), (by simpa using (hZ_bound ⟨12, by decide⟩).2), (by simpa using (hZ_bound ⟨13, by decide⟩).2), (by simpa using hwall_x15 7 (by decide)), (by simpa using (hZ_bound ⟨15, by decide⟩).2), (by simpa using (hZ_bound ⟨16, by decide⟩).2), (by simpa using (hZ_bound ⟨17, by decide⟩).2), (by simpa using (hZ_bound ⟨18, by decide⟩).2), (by simpa using (hZ_bound ⟨19, by decide⟩).2), (by simpa using (hZ_bound ⟨20, by decide⟩).2), (by simpa using hwall_y15 10 (by decide)), (by simpa using hwall_x15 11 (by decide)), (by simpa using hwall_y15 11 (by decide))⟩
    have hpn : ∀ i j : Fin 12, i ≠ j →
        34 < (((node j).1 : ℝ) + vx j - ((node i).1 + vx i)) ^ 2 +
             (((node j).2 : ℝ) + vy j - ((node i).2 + vy i)) ^ 2 := by
      intro i j hij
      simpa [vx, vy] using hp i j hij
    have hall_lt := checkLocalGo_sound hMpos hM4 hZx hZy hpn localCert initLo initHi hLo0 hHi0 hlocal
    have hmax : disp k0 = M := rfl
    dsimp [disp] at hmax
    rcases le_total |vx k0| |vy k0| with hxy | hyx
    · rw [max_eq_right hxy] at hmax
      have h1 := hall_lt ⟨2 * k0.val + 1, by omega⟩
      rw [hZy k0, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000), abs_of_pos hMpos, hmax,
          mul_div_cancel_right₀ _ hMpos.ne'] at h1
      linarith
    · rw [max_eq_left hyx] at hmax
      have h1 := hall_lt ⟨2 * k0.val, by omega⟩
      rw [hZx k0, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000), abs_of_pos hMpos, hmax,
          mul_div_cancel_right₀ _ hMpos.ne'] at h1
      linarith

/-! ## 3. Compact 10-bit Reflective Stream Engine -/

private def Q : Nat := 2000

private def isqrtFast (x : Nat) : Nat :=
  if Nat.beq x 0 then 0
  else
    let g0 :=
      if Nat.ble 64000000 x then 10000
      else if Nat.ble 16000000 x then 6000
      else if Nat.ble 4000000 x then 3000
      else if Nat.ble 1000000 x then 1500
      else if Nat.ble 250000 x then 750
      else if Nat.ble 62500 x then 375
      else if Nat.ble 10000 x then 180
      else if Nat.ble 1000 x then 60
      else 16
    let g1 := Nat.div (Nat.add g0 (Nat.div x g0)) 2
    let g2 := Nat.div (Nat.add g1 (Nat.div x g1)) 2
    let g3 := Nat.div (Nat.add g2 (Nat.div x g2)) 2
    let g4 := Nat.div (Nat.add g3 (Nat.div x g3)) 2
    let g5 := Nat.div (Nat.add g4 (Nat.div x g4)) 2
    if Nat.blt x (Nat.mul g5 g5) then Nat.sub g5 1 else g5

private structure Box where
  xlo : Nat
  xhi : Nat
  ylo : Nat
  yhi : Nat

private structure Boxes where
  b0 : Box
  b1 : Box
  b2 : Box
  b3 : Box
  b4 : Box
  b5 : Box
  b6 : Box
  b7 : Box
  b8 : Box
  b9 : Box
  b10 : Box
  b11 : Box

private def Boxes.get (bs : Boxes) : Nat → Box
  | 0 => bs.b0 | 1 => bs.b1 | 2 => bs.b2 | 3 => bs.b3
  | 4 => bs.b4 | 5 => bs.b5 | 6 => bs.b6 | 7 => bs.b7
  | 8 => bs.b8 | 9 => bs.b9 | 10 => bs.b10 | _ => bs.b11

private def Boxes.set (bs : Boxes) (i : Nat) (b : Box) : Boxes :=
  match bs with
  | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 =>
    match i with
    | 0 => .mk b b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
    | 1 => .mk b0 b b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
    | 2 => .mk b0 b1 b b3 b4 b5 b6 b7 b8 b9 b10 b11
    | 3 => .mk b0 b1 b2 b b4 b5 b6 b7 b8 b9 b10 b11
    | 4 => .mk b0 b1 b2 b3 b b5 b6 b7 b8 b9 b10 b11
    | 5 => .mk b0 b1 b2 b3 b4 b b6 b7 b8 b9 b10 b11
    | 6 => .mk b0 b1 b2 b3 b4 b5 b b7 b8 b9 b10 b11
    | 7 => .mk b0 b1 b2 b3 b4 b5 b6 b b8 b9 b10 b11
    | 8 => .mk b0 b1 b2 b3 b4 b5 b6 b7 b b9 b10 b11
    | 9 => .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b b10 b11
    | 10 => .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b b11
    | _ => .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b

private lemma Boxes.get_set_same (bs : Boxes) {i : Nat} (hi : i < 12) (b : Box) :
    (bs.set i b).get i = b := by
  cases bs; interval_cases i <;> rfl

private lemma Boxes.get_set_ne (bs : Boxes) {i j : Nat} (hi : i < 12) (hj : j < 12) (hne : i ≠ j) (b : Box) :
    (bs.set i b).get j = bs.get j := by
  cases bs; interval_cases i <;> interval_cases j <;> first | exact absurd rfl hne | rfl

private def natMin (a b : Nat) : Nat := if Nat.ble a b then a else b
private def natMax (a b : Nat) : Nat := if Nat.ble a b then b else a

private lemma natMin_le (a b : Nat) {u : ℝ} (ha : u ≤ a) (hb : u ≤ b) : u ≤ (natMin a b : ℝ) := by
  dsimp [natMin]; split_ifs <;> assumption

private lemma natMax_le (a b : Nat) {u : ℝ} (ha : (a : ℝ) ≤ u) (hb : (b : ℝ) ≤ u) : (natMax a b : ℝ) ≤ u := by
  dsimp [natMax]; split_ifs <;> assumption

private def inBox (b : Box) (x y : ℝ) : Prop :=
  (b.xlo : ℝ) ≤ (Q : ℝ) * x ∧ (Q : ℝ) * x ≤ (b.xhi : ℝ) ∧
  (b.ylo : ℝ) ≤ (Q : ℝ) * y ∧ (Q : ℝ) * y ≤ (b.yhi : ℝ)

private def inBoxes (bs : Boxes) (x y : Fin 12 → ℝ) : Prop :=
  ∀ i : Fin 12, inBox (bs.get i.val) (x i) (y i)

private def pairTooClose (a b : Box) : Bool :=
  let d1 := Nat.sub a.xhi b.xlo
  let d2 := Nat.sub b.xhi a.xlo
  let dx := if Nat.ble d2 d1 then d1 else d2
  let e1 := Nat.sub a.yhi b.ylo
  let e2 := Nat.sub b.yhi a.ylo
  let dy := if Nat.ble e2 e1 then e1 else e2
  Nat.ble (Nat.add (Nat.mul dx dx) (Nat.mul dy dy)) 136000000

private lemma sq_diff_le_max_sub {a1 b1 a2 b2 : Nat} {u v : ℝ}
    (hu : (a1 : ℝ) ≤ u ∧ u ≤ (b1 : ℝ)) (hv : (a2 : ℝ) ≤ v ∧ v ≤ (b2 : ℝ)) :
    (u - v) ^ 2 ≤ ((if Nat.ble (b2 - a1) (b1 - a2) then b1 - a2 else b2 - a1 : Nat) : ℝ) ^ 2 := by
  have h1 : u - v ≤ ((b1 - a2 : Nat) : ℝ) := by
    by_cases h : a2 ≤ b1
    · rw [Nat.cast_sub h]; linarith
    · have : b1 - a2 = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
      rw [this]; push_cast
      have : (b1 : ℝ) ≤ (a2 : ℝ) := by exact_mod_cast (le_of_not_ge h)
      linarith
  have h2 : v - u ≤ ((b2 - a1 : Nat) : ℝ) := by
    by_cases h : a1 ≤ b2
    · rw [Nat.cast_sub h]; linarith
    · have : b2 - a1 = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
      rw [this]; push_cast
      have : (b2 : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast (le_of_not_ge h)
      linarith
  split_ifs with hble
  · have hle : b2 - a1 ≤ b1 - a2 := Nat.ble_eq.mp hble
    have hleR : ((b2 - a1 : Nat) : ℝ) ≤ ((b1 - a2 : Nat) : ℝ) := by exact_mod_cast hle
    nlinarith only [mul_nonneg (show 0 ≤ ((b1 - a2 : Nat) : ℝ) - (u - v) by linarith)
                               (show 0 ≤ ((b1 - a2 : Nat) : ℝ) + (u - v) by linarith)]
  · have hlt : b1 - a2 < b2 - a1 := Nat.lt_of_not_ge (fun h => hble (Nat.ble_eq.mpr h))
    have hleR : ((b1 - a2 : Nat) : ℝ) ≤ ((b2 - a1 : Nat) : ℝ) := by exact_mod_cast hlt.le
    nlinarith only [mul_nonneg (show 0 ≤ ((b2 - a1 : Nat) : ℝ) - (u - v) by linarith)
                               (show 0 ≤ ((b2 - a1 : Nat) : ℝ) + (u - v) by linarith)]

private theorem pairTooClose_sound {a b : Box} {x1 y1 x2 y2 : ℝ}
    (hc : pairTooClose a b = true) (ha : inBox a x1 y1) (hb : inBox b x2 y2) :
    (x1 - x2) ^ 2 + (y1 - y2) ^ 2 ≤ 34 := by
  dsimp [pairTooClose] at hc
  change Nat.ble _ 136000000 = true at hc
  have hleN := Nat.ble_eq.mp hc
  have hleR :
      ((if Nat.ble (b.xhi - a.xlo) (a.xhi - b.xlo) then a.xhi - b.xlo else b.xhi - a.xlo : Nat) : ℝ) ^ 2 +
      ((if Nat.ble (b.yhi - a.ylo) (a.yhi - b.ylo) then a.yhi - b.ylo else b.yhi - a.ylo : Nat) : ℝ) ^ 2 ≤
      34 * (Q : ℝ) ^ 2 := by
    have h136 : (136000000 : ℝ) = 34 * (Q : ℝ) ^ 2 := by norm_num [Q]
    rw [← h136, sq, sq]
    exact_mod_cast hleN
  have hx := sq_diff_le_max_sub ⟨ha.1, ha.2.1⟩ ⟨hb.1, hb.2.1⟩
  have hy := sq_diff_le_max_sub ⟨ha.2.2.1, ha.2.2.2⟩ ⟨hb.2.2.1, hb.2.2.2⟩
  have hQ2 : (0 : ℝ) < (Q : ℝ) ^ 2 := by norm_num [Q]
  have hscale : ((Q : ℝ) * x1 - (Q : ℝ) * x2) ^ 2 + ((Q : ℝ) * y1 - (Q : ℝ) * y2) ^ 2 =
      (Q : ℝ) ^ 2 * ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) := by ring
  nlinarith only [hx, hy, hleR, hQ2, hscale]

private def discardBox (b : Box) (s v : Nat) : Box :=
  match s with
  | 0 => .mk b.xlo v b.ylo b.yhi
  | 1 => .mk v b.xhi b.ylo b.yhi
  | 2 => .mk b.xlo b.xhi b.ylo v
  | _ => .mk b.xlo b.xhi v b.yhi

private def keepBox (b : Box) (s v : Nat) : Box :=
  match s with
  | 0 => .mk (natMax b.xlo v) b.xhi b.ylo b.yhi
  | 1 => .mk b.xlo (natMin b.xhi v) b.ylo b.yhi
  | 2 => .mk b.xlo b.xhi (natMax b.ylo v) b.yhi
  | _ => .mk b.xlo b.xhi b.ylo (natMin b.yhi v)

private lemma tighten_sound {bs : Boxes} {x y : Fin 12 → ℝ}
    {i j s v : Nat} (hi12 : i < 12) (hj12 : j < 12) (hne : i ≠ j)
    (hkill : pairTooClose (discardBox (bs.get i) s v) (bs.get j) = true)
    (hbox : inBoxes bs x y)
    (hpairs : ∀ a b : Fin 12, a ≠ b → 34 < (x b - x a) ^ 2 + (y b - y a) ^ 2) :
    inBox (keepBox (bs.get i) s v) (x ⟨i, hi12⟩) (y ⟨i, hi12⟩) := by
  have hi := hbox ⟨i, hi12⟩
  have hj := hbox ⟨j, hj12⟩
  have hneFin : (⟨i, hi12⟩ : Fin 12) ≠ ⟨j, hj12⟩ := fun h => hne (congrArg Fin.val h)
  have hsep := hpairs ⟨j, hj12⟩ ⟨i, hi12⟩ hneFin.symm
  dsimp at hi hj hsep
  match s with
  | 0 =>
    rcases le_or_gt (v : ℝ) ((Q : ℝ) * x ⟨i, hi12⟩) with hok | hbad
    · exact ⟨natMax_le _ _ hi.1 hok, hi.2.1, hi.2.2⟩
    · exfalso
      have hdisc : inBox (discardBox (bs.get i) 0 v) (x ⟨i, hi12⟩) (y ⟨i, hi12⟩) :=
        ⟨hi.1, hbad.le, hi.2.2⟩
      linarith [pairTooClose_sound hkill hdisc hj, hsep]
  | 1 =>
    rcases le_or_gt ((Q : ℝ) * x ⟨i, hi12⟩) (v : ℝ) with hok | hbad
    · exact ⟨hi.1, natMin_le _ _ hi.2.1 hok, hi.2.2⟩
    · exfalso
      have hdisc : inBox (discardBox (bs.get i) 1 v) (x ⟨i, hi12⟩) (y ⟨i, hi12⟩) :=
        ⟨hbad.le, hi.2.1, hi.2.2⟩
      linarith [pairTooClose_sound hkill hdisc hj, hsep]
  | 2 =>
    rcases le_or_gt (v : ℝ) ((Q : ℝ) * y ⟨i, hi12⟩) with hok | hbad
    · exact ⟨hi.1, hi.2.1, natMax_le _ _ hi.2.2.1 hok, hi.2.2.2⟩
    · exfalso
      have hdisc : inBox (discardBox (bs.get i) 2 v) (x ⟨i, hi12⟩) (y ⟨i, hi12⟩) :=
        ⟨hi.1, hi.2.1, hi.2.2.1, hbad.le⟩
      linarith [pairTooClose_sound hkill hdisc hj, hsep]
  | s' + 3 =>
    rcases le_or_gt ((Q : ℝ) * y ⟨i, hi12⟩) (v : ℝ) with hok | hbad
    · exact ⟨hi.1, hi.2.1, hi.2.2.1, natMin_le _ _ hi.2.2.2 hok⟩
    · exfalso
      have hdisc : inBox (discardBox (bs.get i) (s' + 3) v) (x ⟨i, hi12⟩) (y ⟨i, hi12⟩) :=
        ⟨hi.1, hi.2.1, hbad.le, hi.2.2.2⟩
      linarith [pairTooClose_sound hkill hdisc hj, hsep]

private lemma nat_beq_false (a b : Nat) : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h e
    subst b
    simp at h
  · intro h
    cases he : Nat.beq a b
    · rfl
    · exact False.elim (h (Nat.beq_eq.mp he))

private def tightenBound (bi bj : Box) (s : Nat) : Option Nat :=
  if Nat.blt s 2 then
    let e1 := Nat.sub bi.yhi bj.ylo
    let e2 := Nat.sub bj.yhi bi.ylo
    let dy := if Nat.ble e2 e1 then e1 else e2
    let dy2 := Nat.mul dy dy
    if Nat.blt 136000000 dy2 then none
    else
      let d := isqrtFast (Nat.sub 136000000 dy2)
      some (if Nat.beq s 0 then natMin bi.xhi (Nat.add bj.xlo d) else natMax bi.xlo (Nat.sub bj.xhi d))
  else
    let d1 := Nat.sub bi.xhi bj.xlo
    let d2 := Nat.sub bj.xhi bi.xlo
    let dx := if Nat.ble d2 d1 then d1 else d2
    let dx2 := Nat.mul dx dx
    if Nat.blt 136000000 dx2 then none
    else
      let d := isqrtFast (Nat.sub 136000000 dx2)
      some (if Nat.beq s 2 then natMin bi.yhi (Nat.add bj.ylo d) else natMax bi.ylo (Nat.sub bj.yhi d))

private def applyDirOp (bs : Boxes) (i j s : Nat) : Option Boxes :=
  if Nat.beq i j then none
  else match tightenBound (bs.get i) (bs.get j) s with
    | none => none
    | some v =>
      if pairTooClose (discardBox (bs.get i) s v) (bs.get j)
      then some (bs.set i (keepBox (bs.get i) s v)) else none

private lemma applyDirOp_sound {bs bs' : Boxes} {x y : Fin 12 → ℝ}
    {i j s : Nat} (hi12 : i < 12) (hj12 : j < 12)
    (h : applyDirOp bs i j s = some bs') (hbox : inBoxes bs x y)
    (hp : ∀ a b : Fin 12, a ≠ b → 34 < (x b - x a) ^ 2 + (y b - y a) ^ 2) :
    inBoxes bs' x y := by
  by_cases hij : i = j
  · simp [applyDirOp, hij] at h
  · have hneq : Nat.beq i j = false := (nat_beq_false i j).mpr hij
    cases htb : tightenBound (bs.get i) (bs.get j) s with
    | none => simp [applyDirOp, hneq, htb] at h
    | some v =>
      by_cases hkill : pairTooClose (discardBox (bs.get i) s v) (bs.get j) = true
      · simp only [applyDirOp, hneq, Bool.false_eq_true, ↓reduceIte,
          htb, hkill, Option.some.injEq] at h
        subst bs'
        intro k
        by_cases hk : i = k.val
        · rw [← hk, Boxes.get_set_same bs hi12]
          have hkFin : (⟨i, hi12⟩ : Fin 12) = k := Fin.ext hk
          simpa only [hkFin] using tighten_sound hi12 hj12 hij hkill hbox hp
        · rw [Boxes.get_set_ne bs hi12 k.isLt hk]
          exact hbox k
      · simp [applyDirOp, hneq, htb, hkill] at h

private def boxNearNode (fl sw : Bool) (b : Box) (nx ny : Nat) : Bool :=
  let xlo0 := if sw then b.ylo else b.xlo
  let xhi0 := if sw then b.yhi else b.xhi
  let ylo0 := if sw then b.xlo else b.ylo
  let yhi0 := if sw then b.xhi else b.yhi
  let xlo1 := if fl then Nat.sub 30000 xhi0 else xlo0
  let xhi1 := if fl then Nat.sub 30000 xlo0 else xhi0
  Nat.ble b.xhi 30000 && Nat.ble b.yhi 30000 &&
  Nat.ble nx (Nat.add xlo1 500) && Nat.ble xhi1 (Nat.add nx 500) &&
  Nat.ble ny (Nat.add ylo0 500) && Nat.ble yhi0 (Nat.add ny 500)

private lemma boxNearNode_sound {fl sw : Bool} {b : Box} {nx ny : Nat} {x y nxR nyR : ℝ}
    (hc : boxNearNode fl sw b nx ny = true)
    (hb : inBox b x y)
    (hnx : (nx : ℝ) = (Q : ℝ) * nxR) (hny : (ny : ℝ) = (Q : ℝ) * nyR) :
    |(if fl then 15 - (if sw then y else x) else (if sw then y else x)) - nxR| ≤ 1 / 4 ∧
    |(if sw then x else y) - nyR| ≤ 1 / 4 := by
  dsimp [boxNearNode] at hc
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨bx30, by30⟩, h1'⟩, h2'⟩, h3'⟩, h4'⟩
  rcases hb with ⟨hxlo, hxhi, hylo, hyhi⟩
  have hQeq : (Q : ℝ) = 2000 := by norm_num [Q]
  rw [hQeq] at hxlo hxhi hylo hyhi hnx hny
  have boundX :
      2000 * (if fl then 15 - (if sw then y else x) else (if sw then y else x)) ≤ (nx : ℝ) + 500 ∧
      (nx : ℝ) - 500 ≤ 2000 * (if fl then 15 - (if sw then y else x) else (if sw then y else x)) := by
    cases sw <;> cases fl <;> dsimp at h1' h2' ⊢
    · have a1 : (nx : ℝ) ≤ (b.xlo : ℝ) + 500 := by exact_mod_cast h1'
      have a2 : (b.xhi : ℝ) ≤ (nx : ℝ) + 500 := by exact_mod_cast h2'
      constructor <;> linarith
    · have hxlo30 : b.xlo ≤ 30000 := le_trans (by exact_mod_cast (show (b.xlo : ℝ) ≤ (b.xhi : ℝ) by linarith)) bx30
      have a1 : (nx : ℝ) ≤ (30000 - (b.xhi : ℝ)) + 500 := by
        have := (Nat.cast_le (α := ℝ)).mpr h1'
        rwa [Nat.cast_add, Nat.cast_sub bx30] at this
      have a2 : (30000 - (b.xlo : ℝ)) ≤ (nx : ℝ) + 500 := by
        have := (Nat.cast_le (α := ℝ)).mpr h2'
        rwa [Nat.cast_add, Nat.cast_sub hxlo30] at this
      constructor <;> linarith
    · have a1 : (nx : ℝ) ≤ (b.ylo : ℝ) + 500 := by exact_mod_cast h1'
      have a2 : (b.yhi : ℝ) ≤ (nx : ℝ) + 500 := by exact_mod_cast h2'
      constructor <;> linarith
    · have hylo30 : b.ylo ≤ 30000 := le_trans (by exact_mod_cast (show (b.ylo : ℝ) ≤ (b.yhi : ℝ) by linarith)) by30
      have a1 : (nx : ℝ) ≤ (30000 - (b.yhi : ℝ)) + 500 := by
        have := (Nat.cast_le (α := ℝ)).mpr h1'
        rwa [Nat.cast_add, Nat.cast_sub by30] at this
      have a2 : (30000 - (b.ylo : ℝ)) ≤ (nx : ℝ) + 500 := by
        have := (Nat.cast_le (α := ℝ)).mpr h2'
        rwa [Nat.cast_add, Nat.cast_sub hylo30] at this
      constructor <;> linarith
  have boundY :
      2000 * (if sw then x else y) ≤ (ny : ℝ) + 500 ∧
      (ny : ℝ) - 500 ≤ 2000 * (if sw then x else y) := by
    cases sw <;> dsimp at h3' h4' ⊢
    · have a3 : (ny : ℝ) ≤ (b.ylo : ℝ) + 500 := by exact_mod_cast h3'
      have a4 : (b.yhi : ℝ) ≤ (ny : ℝ) + 500 := by exact_mod_cast h4'
      constructor <;> linarith
    · have a3 : (ny : ℝ) ≤ (b.xlo : ℝ) + 500 := by exact_mod_cast h3'
      have a4 : (b.xhi : ℝ) ≤ (ny : ℝ) + 500 := by exact_mod_cast h4'
      constructor <;> linarith
  rw [abs_le, abs_le]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private def nextTok : Nat × List Nat → Option (Nat × (Nat × List Nat))
  | (cur, rest) =>
    if Nat.beq cur 0 then
      match rest with
      | [] => none
      | h :: t => if Nat.beq h 0 then none else some (Nat.mod h 1024, (Nat.div h 1024, t))
    else
      some (Nat.mod cur 1024, (Nat.div cur 1024, rest))

private def read12Perm (st : Nat × List Nat) (k : Nat) (acc : List Nat) : Option (List Nat × (Nat × List Nat)) :=
  match k with
  | 0 => some (acc.reverse, st)
  | n + 1 =>
    match nextTok st with
    | none => none
    | some (w, st') =>
      if Nat.beq w 0 then none
      else
        let val := Nat.sub w 1
        let a := Nat.mod val 12
        let b := Nat.div val 12
        if Nat.blt b 12 then read12Perm st' n (b :: a :: acc) else none

private def nodup12 : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !(Nat.beq x y)) && nodup12 xs

private lemma nodup12_sound : ∀ xs : List Nat, nodup12 xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodup12, Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨?_, nodup12_sound xs h.2⟩
    intro hmem
    have hx := List.all_eq_true.mp h.1 x hmem
    simp at hx

private def nodeAt : Nat → Nat × Nat
  | 0 => (0,0) | 1 => (20000,0) | 2 => (10000,6000) | 3 => (30000,6000)
  | 4 => (0,12000) | 5 => (20000,12000) | 6 => (10000,18000) | 7 => (30000,18000)
  | 8 => (0,24000) | 9 => (20000,24000) | 10 => (10000,30000) | _ => (30000,30000)

private lemma nodeAt_eq (k : Fin 12) :
    ((nodeAt k.val).1 : ℝ) = (Q : ℝ) * ((node k).1 : ℝ) ∧
    ((nodeAt k.val).2 : ℝ) = (Q : ℝ) * ((node k).2 : ℝ) := by
  fin_cases k <;> norm_num [nodeAt, node, Q]

private def checkPermNear (fl sw : Bool) (bs : Boxes) : List Nat → Nat → Bool
  | [], _ => true
  | p :: ps, k =>
    let nd := nodeAt k
    boxNearNode fl sw (bs.get p) nd.1 nd.2 && checkPermNear fl sw bs ps (Nat.add k 1)

private lemma checkPermNear_get (fl sw : Bool) (bs : Boxes) :
    ∀ (pm : List Nat) (k : Nat), checkPermNear fl sw bs pm k = true →
    ∀ (t : Nat) (ht : t < pm.length),
      boxNearNode fl sw (bs.get pm[t]) (nodeAt (k + t)).1 (nodeAt (k + t)).2 = true
  | [], _, _, _, ht => by simp at ht
  | _ :: _, _, h, 0, _ => by
    simp only [checkPermNear, Bool.and_eq_true] at h
    simpa using h.1
  | _ :: ps, k, h, t + 1, ht => by
    simp only [checkPermNear, Bool.and_eq_true] at h
    have ih := checkPermNear_get fl sw bs ps (k + 1) h.2 t (by simpa using ht)
    simpa [Nat.add_assoc, Nat.add_comm 1 t] using ih

private lemma basin_contra {fl sw : Bool} {bs : Boxes} {pm : List Nat}
    {x y : Fin 12 → ℝ}
    (hlen : pm.length = 12) (hlt : ∀ p ∈ pm, p < 12) (hnd : pm.Nodup)
    (hnear : checkPermNear fl sw bs pm 0 = true)
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (hp : ∀ i j, i ≠ j → 34 < (x j - x i) ^ 2 + (y j - y i) ^ 2)
    (hbox : inBoxes bs x y) : False := by
  let f : Fin 12 → Fin 12 := fun k => ⟨pm[k.val]'(by omega), hlt _ (List.getElem_mem _)⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hval : pm[(⟨a.val, by omega⟩ : Fin pm.length).val] = pm[(⟨b.val, by omega⟩ : Fin pm.length).val] :=
      congrArg Fin.val hab
    have hidx := List.nodup_iff_injective_getElem.mp hnd hval
    exact Fin.ext (congrArg (Fin.val : Fin pm.length → ℕ) hidx)
  let e : Equiv.Perm (Fin 12) := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, rfl⟩)
  let X (k : Fin 12) : ℝ :=
    if fl then 15 - (if sw then y (e k) else x (e k)) else (if sw then y (e k) else x (e k))
  let Y (k : Fin 12) : ℝ :=
    if sw then x (e k) else y (e k)
  have hW : ∀ k, 0 ≤ X k ∧ X k ≤ 15 ∧ 0 ≤ Y k ∧ Y k ≤ 15 := by
    intro k
    obtain ⟨a, b, c, d⟩ := hw (e k)
    cases sw <;> cases fl <;> dsimp [X, Y] <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hP : ∀ i j, i ≠ j → 34 < (X j - X i) ^ 2 + (Y j - Y i) ^ 2 := by
    intro i j hij
    have sep := hp (e i) (e j) (e.injective.ne hij)
    cases sw <;> cases fl <;> dsimp [X, Y] <;> nlinarith only [sep]
  have hN : ∀ k : Fin 12, |X k - (node k).1| ≤ 1 / 4 ∧ |Y k - (node k).2| ≤ 1 / 4 := by
    intro k
    have hc := checkPermNear_get fl sw bs pm 0 hnear k.val (by omega)
    simp only [Nat.zero_add] at hc
    have hb := hbox (f k)
    have hns := nodeAt_eq k
    have hek : e k = f k := rfl
    have hbn := boxNearNode_sound hc hb hns.1 hns.2
    simpa only [X, Y, hek] using hbn
  exact local_contra_quarter X Y hW hP local_ok hN

private def stepIJ (r : Nat) : Nat × Nat :=
  let i := Nat.div r 11
  let j0 := Nat.mod r 11
  (i, if Nat.blt j0 i then j0 else Nat.add j0 1)

private lemma stepIJ_lt {r : Nat} (hr : r < 132) :
    (stepIJ r).1 < 12 ∧ (stepIJ r).2 < 12 := by
  dsimp [stepIJ]
  change r / 11 < 12 ∧ (if Nat.blt (r % 11) (r / 11) then r % 11 else r % 11 + 1) < 12
  split_ifs with h
  · exact ⟨by omega, by have := Nat.blt_eq.mp h; omega⟩
  · exact ⟨by omega, by omega⟩

private def checkStream (fuel : Nat) (bs : Boxes) (st : Nat × List Nat) : Option (Nat × List Nat) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match nextTok st with
    | none => none
    | some (tok, st1) =>
      if Nat.beq tok 0 then none
      else
        let code := Nat.sub tok 1
        if Nat.blt code 528 then
          let p := stepIJ (Nat.div code 4)
          match applyDirOp bs p.1 p.2 (Nat.mod code 4) with
          | none => none
          | some nbs => checkStream f nbs st1
        else if Nat.blt code 660 then
          let p := stepIJ (Nat.sub code 528)
          if !(Nat.beq p.1 p.2) && pairTooClose (bs.get p.1) (bs.get p.2) then some st1 else none
        else if Nat.blt code 684 then
          let r := Nat.sub code 660
          let i := Nat.div r 2
          let isY := Nat.beq (Nat.mod r 2) 1
          match nextTok st1 with
          | none => none
          | some (w1, st2) =>
            match nextTok st2 with
            | none => none
            | some (w2, st3) =>
              if Nat.beq w1 0 || Nat.beq w2 0 then none
              else
                let v := Nat.add (Nat.sub w1 1) (Nat.mul 1023 (Nat.sub w2 1))
                let bi := bs.get i
                let bLo := if isY then Box.mk bi.xlo bi.xhi bi.ylo (natMin bi.yhi v) else Box.mk bi.xlo (natMin bi.xhi v) bi.ylo bi.yhi
                let bHi := if isY then Box.mk bi.xlo bi.xhi (natMax bi.ylo v) bi.yhi else Box.mk (natMax bi.xlo v) bi.xhi bi.ylo bi.yhi
                match checkStream f (bs.set i bLo) st3 with
                | none => none
                | some st4 => checkStream f (bs.set i bHi) st4
        else if Nat.blt code 688 then
          let r := Nat.sub code 684
          let fl := Nat.beq (Nat.mod r 2) 1
          let sw := Nat.beq (Nat.div r 2) 1
          match read12Perm st1 6 [] with
          | none => none
          | some (pm, st2) =>
            if Nat.beq pm.length 12 && pm.all (fun p => Nat.blt p 12) && nodup12 pm &&
               checkPermNear fl sw bs pm 0 then some st2 else none
        else none

private lemma inBoxes_set {bs : Boxes} {x y : Fin 12 → ℝ} {i : Nat} {b : Box}
    (hi : i < 12) (h : inBoxes bs x y)
    (hb : inBox b (x ⟨i, hi⟩) (y ⟨i, hi⟩)) : inBoxes (bs.set i b) x y := by
  intro k
  by_cases hk : i = k.val
  · rw [← hk, Boxes.get_set_same bs hi]
    have he : (⟨i, hi⟩ : Fin 12) = k := Fin.ext hk
    exact he ▸ hb
  · rw [Boxes.get_set_ne bs hi k.isLt hk]
    exact h k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem checkStream_sound :
    ∀ (fuel : Nat) {bs : Boxes} {st st' : Nat × List Nat} {x y : Fin 12 → ℝ},
      checkStream fuel bs st = some st' →
      (∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15) →
      (∀ i j, i ≠ j → 34 < (x j - x i) ^ 2 + (y j - y i) ^ 2) →
      inBoxes bs x y → False
  | 0, _, _, _, _, _, hc, _, _, _ => by simp [checkStream] at hc
  | f + 1, bs, st, st', x, y, hc, hw, hp, hbox => by
    dsimp [checkStream] at hc
    cases hnt : nextTok st with
    | none => simp [hnt] at hc
    | some p0 =>
      rw [hnt] at hc
      rcases p0 with ⟨tok, st1⟩
      dsimp at hc
      by_cases h0 : Nat.beq tok 0 = true
      · simp [h0] at hc
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc
        set code := tok - 1
        by_cases h528 : Nat.blt code 528 = true
        · simp only [h528, ↓reduceIte] at hc
          have hcode : code < 528 := Nat.blt_eq.mp h528
          have hr : Nat.div code 4 < 132 := by change code / 4 < 132; omega
          obtain ⟨hi12, hj12⟩ := stepIJ_lt hr
          cases hop : applyDirOp bs (stepIJ (Nat.div code 4)).1 (stepIJ (Nat.div code 4)).2 (Nat.mod code 4) with
          | none => simp [hop] at hc
          | some nbs =>
            rw [hop] at hc
            exact checkStream_sound f hc hw hp (applyDirOp_sound hi12 hj12 hop hbox hp)
        · simp only [h528, Bool.false_eq_true, ↓reduceIte] at hc
          have hc528 : 528 ≤ code := by
            have hn : ¬ code < 528 := fun h => h528 (Nat.blt_eq.mpr h)
            omega
          by_cases h660 : Nat.blt code 660 = true
          · simp only [h660, ↓reduceIte] at hc
            have hc660 : code < 660 := Nat.blt_eq.mp h660
            have hr : code - 528 < 132 := by omega
            obtain ⟨hi12, hj12⟩ := stepIJ_lt hr
            by_cases hkill : (!(Nat.beq (stepIJ (code - 528)).1 (stepIJ (code - 528)).2) &&
                pairTooClose (bs.get (stepIJ (code - 528)).1) (bs.get (stepIJ (code - 528)).2)) = true
            · simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_false] at hkill
              have hneFin : (⟨(stepIJ (code - 528)).1, hi12⟩ : Fin 12) ≠
                  ⟨(stepIJ (code - 528)).2, hj12⟩ := fun e => hkill.1 (congrArg Fin.val e)
              have hclose := pairTooClose_sound hkill.2
                (hbox ⟨_, hi12⟩) (hbox ⟨_, hj12⟩)
              linarith [hp _ _ hneFin.symm]
            · simp [hkill] at hc
          · simp only [h660, Bool.false_eq_true, ↓reduceIte] at hc
            have hc660 : 660 ≤ code := by
              have hn : ¬ code < 660 := fun h => h660 (Nat.blt_eq.mpr h)
              omega
            by_cases h684 : Nat.blt code 684 = true
            · simp only [h684, ↓reduceIte] at hc
              have hc684 : code < 684 := Nat.blt_eq.mp h684
              have hi12 : Nat.div (code - 660) 2 < 12 := by change (code - 660) / 2 < 12; omega
              cases hnt1 : nextTok st1 with
              | none => simp [hnt1] at hc
              | some p1 =>
                rw [hnt1] at hc
                rcases p1 with ⟨w1, st2⟩
                dsimp only at hc
                cases hnt2 : nextTok st2 with
                | none => simp [hnt2] at hc
                | some p2 =>
                  rw [hnt2] at hc
                  rcases p2 with ⟨w2, st3⟩
                  dsimp at hc
                  by_cases hw12 : (Nat.beq w1 0 || Nat.beq w2 0) = true
                  · simp [hw12] at hc
                  · simp only [hw12, Bool.false_eq_true, ↓reduceIte] at hc
                    set i := Nat.div (code - 660) 2
                    set isY := Nat.beq (Nat.mod (code - 660) 2) 1
                    set v := (w1 - 1) + 1023 * (w2 - 1)
                    let bi := bs.get i
                    let bLo := if isY then Box.mk bi.xlo bi.xhi bi.ylo (natMin bi.yhi v) else Box.mk bi.xlo (natMin bi.xhi v) bi.ylo bi.yhi
                    let bHi := if isY then Box.mk bi.xlo bi.xhi (natMax bi.ylo v) bi.yhi else Box.mk (natMax bi.xlo v) bi.xhi bi.ylo bi.yhi
                    change (match checkStream f (bs.set i bLo) st3 with
                      | none => none
                      | some st4 => checkStream f (bs.set i bHi) st4) = some st' at hc
                    cases hlo : checkStream f (bs.set i bLo) st3 with
                    | none => simp [hlo] at hc
                    | some st4 =>
                      rw [hlo] at hc
                      have hbi := hbox ⟨i, hi12⟩
                      dsimp at hbi
                      cases hisY : isY
                      · simp only [bLo, bHi, hisY, Bool.false_eq_true, ↓reduceIte] at hlo hc
                        rcases le_total ((Q : ℝ) * x ⟨i, hi12⟩) (v : ℝ) with hxle | hxge
                        · exact checkStream_sound f hlo hw hp
                            (inBoxes_set hi12 hbox ⟨hbi.1, natMin_le _ _ hbi.2.1 hxle, hbi.2.2⟩)
                        · exact checkStream_sound f hc hw hp
                            (inBoxes_set hi12 hbox ⟨natMax_le _ _ hbi.1 hxge, hbi.2.1, hbi.2.2⟩)
                      · simp only [bLo, bHi, hisY, ↓reduceIte] at hlo hc
                        rcases le_total ((Q : ℝ) * y ⟨i, hi12⟩) (v : ℝ) with hyle | hyge
                        · exact checkStream_sound f hlo hw hp
                            (inBoxes_set hi12 hbox ⟨hbi.1, hbi.2.1, hbi.2.2.1, natMin_le _ _ hbi.2.2.2 hyle⟩)
                        · exact checkStream_sound f hc hw hp
                            (inBoxes_set hi12 hbox ⟨hbi.1, hbi.2.1, natMax_le _ _ hbi.2.2.1 hyge, hbi.2.2.2⟩)
            · simp only [h684, Bool.false_eq_true, ↓reduceIte] at hc
              by_cases h688 : Nat.blt code 688 = true
              · simp only [h688, ↓reduceIte] at hc
                cases hpm : read12Perm st1 6 [] with
                | none => simp [hpm] at hc
                | some p2 =>
                  rw [hpm] at hc
                  rcases p2 with ⟨pm, st2⟩
                  dsimp at hc
                  by_cases hcond : (Nat.beq pm.length 12 && pm.all (fun p => Nat.blt p 12) && nodup12 pm &&
                      checkPermNear (Nat.beq (Nat.mod (code - 684) 2) 1) (Nat.beq (Nat.div (code - 684) 2) 1) bs pm 0) = true
                  · simp only [Bool.and_eq_true] at hcond
                    have hlen : pm.length = 12 := Nat.beq_eq.mp hcond.1.1.1
                    have hlt : ∀ p ∈ pm, p < 12 := fun p hp =>
                      Nat.blt_eq.mp (List.all_eq_true.mp hcond.1.1.2 p hp)
                    have hnd : pm.Nodup := nodup12_sound pm hcond.1.2
                    exact basin_contra hlen hlt hnd hcond.2 hw hp hbox
                  · simp [hcond] at hc
              · simp [h688] at hc

/-! ## 4. Coarse 3x3 Grid Classification and D4 Symmetry -/

private structure Grid where
  c00 : Nat
  c10 : Nat
  c20 : Nat
  c01 : Nat
  c11 : Nat
  c21 : Nat
  c02 : Nat
  c12 : Nat
  c22 : Nat

private def Grid.inRange (g : Grid) : Prop :=
  g.c00 < 4 ∧ g.c10 < 4 ∧ g.c20 < 4 ∧
  g.c01 < 4 ∧ g.c11 < 4 ∧ g.c21 < 4 ∧
  g.c02 < 4 ∧ g.c12 < 4 ∧ g.c22 < 4

private def Grid.key (g : Grid) : Nat :=
  Nat.add g.c00 (Nat.mul 4 (Nat.add g.c10 (Nat.mul 4 (Nat.add g.c20 (Nat.mul 4
    (Nat.add g.c01 (Nat.mul 4 (Nat.add g.c11 (Nat.mul 4 (Nat.add g.c21 (Nat.mul 4
    (Nat.add g.c02 (Nat.mul 4 (Nat.add g.c12 (Nat.mul 4 g.c22)))))))))))))))

private def decodeKey (k : Nat) : Grid :=
  let c00 := Nat.mod k 4; let k := Nat.div k 4
  let c10 := Nat.mod k 4; let k := Nat.div k 4
  let c20 := Nat.mod k 4; let k := Nat.div k 4
  let c01 := Nat.mod k 4; let k := Nat.div k 4
  let c11 := Nat.mod k 4; let k := Nat.div k 4
  let c21 := Nat.mod k 4; let k := Nat.div k 4
  let c02 := Nat.mod k 4; let k := Nat.div k 4
  let c12 := Nat.mod k 4; let k := Nat.div k 4
  let c22 := Nat.mod k 4
  ⟨c00, c10, c20, c01, c11, c21, c02, c12, c22⟩

private lemma nat_mod_div4 {a b : Nat} (ha : a < 4) :
    Nat.mod (Nat.add a (Nat.mul 4 b)) 4 = a ∧ Nat.div (Nat.add a (Nat.mul 4 b)) 4 = b :=
  ⟨by change (a + 4 * b) % 4 = a; omega, by change (a + 4 * b) / 4 = b; omega⟩

private lemma decodeKey_key (g : Grid) (h : g.inRange) : decodeKey g.key = g := by
  rcases g with ⟨c00, c10, c20, c01, c11, c21, c02, c12, c22⟩
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 h8
  let b8 := c22
  let b7 := Nat.add c12 (Nat.mul 4 b8)
  let b6 := Nat.add c02 (Nat.mul 4 b7)
  let b5 := Nat.add c21 (Nat.mul 4 b6)
  let b4 := Nat.add c11 (Nat.mul 4 b5)
  let b3 := Nat.add c01 (Nat.mul 4 b4)
  let b2 := Nat.add c20 (Nat.mul 4 b3)
  let b1 := Nat.add c10 (Nat.mul 4 b2)
  let b0 := Nat.add c00 (Nat.mul 4 b1)
  change decodeKey b0 = _
  dsimp only [decodeKey]
  rw [(nat_mod_div4 (b := b1) h0).1, (nat_mod_div4 (b := b1) h0).2]
  rw [(nat_mod_div4 (b := b2) h1).1, (nat_mod_div4 (b := b2) h1).2]
  rw [(nat_mod_div4 (b := b3) h2).1, (nat_mod_div4 (b := b3) h2).2]
  rw [(nat_mod_div4 (b := b4) h3).1, (nat_mod_div4 (b := b4) h3).2]
  rw [(nat_mod_div4 (b := b5) h4).1, (nat_mod_div4 (b := b5) h4).2]
  rw [(nat_mod_div4 (b := b6) h5).1, (nat_mod_div4 (b := b6) h5).2]
  rw [(nat_mod_div4 (b := b7) h6).1, (nat_mod_div4 (b := b7) h6).2]
  rw [(nat_mod_div4 (b := b8) h7).1, (nat_mod_div4 (b := b8) h7).2]
  have hb8 : Nat.mod b8 4 = c22 := Nat.mod_eq_of_lt h8
  rw [hb8]

private def cellCnt : Nat → Nat
  | 0 => 0 | 1 => 1 | _ => 2

private def flipD : Nat → Nat
  | 2 => 3 | 3 => 2 | x => x

private lemma flipD_lt4 {s : Nat} (h : s < 4) : flipD s < 4 := by
  interval_cases s <;> decide

private def Grid.flipX (g : Grid) : Grid :=
  ⟨flipD g.c20, flipD g.c10, flipD g.c00,
   flipD g.c21, flipD g.c11, flipD g.c01,
   flipD g.c22, flipD g.c12, flipD g.c02⟩

private def Grid.flipY (g : Grid) : Grid :=
  ⟨flipD g.c02, flipD g.c12, flipD g.c22,
   flipD g.c01, flipD g.c11, flipD g.c21,
   flipD g.c00, flipD g.c10, flipD g.c20⟩

private def Grid.swapXY (g : Grid) : Grid :=
  ⟨g.c00, g.c01, g.c02, g.c10, g.c11, g.c12, g.c20, g.c21, g.c22⟩

private def Grid.sym (g : Grid) (s : Nat) : Grid :=
  match s with
  | 0 => g | 1 => g.flipX | 2 => g.flipY | 3 => g.flipX.flipY
  | 4 => g.swapXY | 5 => g.swapXY.flipX | 6 => g.swapXY.flipY | _ => g.swapXY.flipX.flipY

private lemma Grid.flipX_inRange {g : Grid} (h : g.inRange) : g.flipX.inRange := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨flipD_lt4 h2, flipD_lt4 h1, flipD_lt4 h0, flipD_lt4 h5, flipD_lt4 h4, flipD_lt4 h3,
         flipD_lt4 h8, flipD_lt4 h7, flipD_lt4 h6⟩

private lemma Grid.flipY_inRange {g : Grid} (h : g.inRange) : g.flipY.inRange := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨flipD_lt4 h6, flipD_lt4 h7, flipD_lt4 h8, flipD_lt4 h3, flipD_lt4 h4, flipD_lt4 h5,
         flipD_lt4 h0, flipD_lt4 h1, flipD_lt4 h2⟩

private lemma Grid.swapXY_inRange {g : Grid} (h : g.inRange) : g.swapXY.inRange := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨h0, h3, h6, h1, h4, h7, h2, h5, h8⟩

private lemma Grid.sym_inRange {g : Grid} (h : g.inRange) (s : Nat) : (g.sym s).inRange := by
  rcases s with _ | _ | _ | _ | _ | _ | _ | s <;> dsimp [Grid.sym]
  · exact h
  · exact Grid.flipX_inRange h
  · exact Grid.flipY_inRange h
  · exact Grid.flipY_inRange (Grid.flipX_inRange h)
  · exact Grid.swapXY_inRange h
  · exact Grid.flipX_inRange (Grid.swapXY_inRange h)
  · exact Grid.flipY_inRange (Grid.swapXY_inRange h)
  · exact Grid.flipY_inRange (Grid.flipX_inRange (Grid.swapXY_inRange h))

private def Grid.canonKey (g : Grid) : Nat :=
  let k0 := g.key
  let fold1 (b : Nat) (s : Nat) : Nat := let ks := (g.sym s).key; if Nat.blt ks b then ks else b
  [1,2,3,4,5,6,7].foldl fold1 k0

private lemma exists_sym_key_eq_canonKey (g : Grid) :
    ∃ s : Nat, s < 8 ∧ g.canonKey = (g.sym s).key := by
  let f (b s : Nat) := if Nat.blt (g.sym s).key b then (g.sym s).key else b
  have fold_mem (ss : List Nat) (hs : ∀ s ∈ ss, s < 8) (b : Nat)
      (hb : ∃ s : Nat, s < 8 ∧ b = (g.sym s).key) :
      ∃ s : Nat, s < 8 ∧ ss.foldl f b = (g.sym s).key := by
    induction ss generalizing b with
    | nil => exact hb
    | cons a as ih =>
      refine ih (fun s hs' => hs s (List.mem_cons_of_mem _ hs')) (f b a) ?_
      by_cases h : Nat.blt (g.sym a).key b = true
      · exact ⟨a, hs a (by simp), by simp only [f, h, ↓reduceIte]⟩
      · simpa only [f, h, Bool.false_eq_true, ↓reduceIte] using hb
  exact fold_mem [1,2,3,4,5,6,7] (by simp) g.key ⟨0, by decide, rfl⟩

private def cellBoxes (c r s : Nat) : List Box :=
  let x0 := Nat.mul (Nat.mul 5 c) Q
  let y0 := Nat.mul (Nat.mul 5 r) Q
  match s with
  | 1 => [⟨x0, Nat.add x0 10000, y0, Nat.add y0 10000⟩]
  | 2 => [⟨x0, Nat.add x0 4000, y0, Nat.add y0 4000⟩,
          ⟨Nat.add x0 6000, Nat.add x0 10000, Nat.add y0 6000, Nat.add y0 10000⟩]
  | 3 => [⟨x0, Nat.add x0 4000, Nat.add y0 6000, Nat.add y0 10000⟩,
          ⟨Nat.add x0 6000, Nat.add x0 10000, y0, Nat.add y0 4000⟩]
  | _ => []

private def initBoxesList (g : Grid) : List Box :=
  cellBoxes 0 0 g.c00 ++ cellBoxes 1 0 g.c10 ++ cellBoxes 2 0 g.c20 ++
  cellBoxes 0 1 g.c01 ++ cellBoxes 1 1 g.c11 ++ cellBoxes 2 1 g.c21 ++
  cellBoxes 0 2 g.c02 ++ cellBoxes 1 2 g.c12 ++ cellBoxes 2 2 g.c22

private def boxesOfList : List Box → Boxes
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11] =>
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩
  | _ =>
    let z : Box := ⟨0, 0, 0, 0⟩
    ⟨z, z, z, z, z, z, z, z, z, z, z, z⟩

private def initBoxes (g : Grid) : Boxes := boxesOfList (initBoxesList g)

private def validRow (a b c : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add (cellCnt a) (cellCnt b)) (cellCnt c)) 5 &&
  !((Nat.beq a 2 && Nat.beq b 3) || (Nat.beq a 3 && Nat.beq b 2) ||
    (Nat.beq b 2 && Nat.beq c 3) || (Nat.beq b 3 && Nat.beq c 2))

private def compatRows (r0 r1 : Nat × Nat × Nat) : Bool :=
  let (a0, b0, c0) := r0
  let (a1, b1, c1) := r1
  !((Nat.beq a0 2 && Nat.beq a1 3) || (Nat.beq a0 3 && Nat.beq a1 2) ||
    (Nat.beq b0 2 && Nat.beq b1 3) || (Nat.beq b0 3 && Nat.beq b1 2) ||
    (Nat.beq c0 2 && Nat.beq c1 3) || (Nat.beq c0 3 && Nat.beq c1 2) ||
    (Nat.beq a0 2 && Nat.beq b1 2) || (Nat.beq b0 2 && Nat.beq c1 2) ||
    (Nat.beq b0 3 && Nat.beq a1 3) || (Nat.beq c0 3 && Nat.beq b1 3)) &&
  let d (x : Nat) : Nat := if Nat.ble 2 x then 1 else 0
  Nat.ble (Nat.add (Nat.add (d a0) (d b0)) (Nat.add (d a1) (d b1))) 2 &&
  Nat.ble (Nat.add (Nat.add (d b0) (d c0)) (Nat.add (d b1) (d c1))) 2

private def validGrid (g : Grid) : Bool :=
  Nat.blt g.c00 4 && Nat.blt g.c10 4 && Nat.blt g.c20 4 &&
  Nat.blt g.c01 4 && Nat.blt g.c11 4 && Nat.blt g.c21 4 &&
  Nat.blt g.c02 4 && Nat.blt g.c12 4 && Nat.blt g.c22 4 &&
  validRow g.c00 g.c10 g.c20 && validRow g.c01 g.c11 g.c21 && validRow g.c02 g.c12 g.c22 &&
  compatRows (g.c00, g.c10, g.c20) (g.c01, g.c11, g.c21) &&
  compatRows (g.c01, g.c11, g.c21) (g.c02, g.c12, g.c22) &&
  Nat.beq (cellCnt g.c00 + cellCnt g.c10 + cellCnt g.c20 +
    cellCnt g.c01 + cellCnt g.c11 + cellCnt g.c21 +
    cellCnt g.c02 + cellCnt g.c12 + cellCnt g.c22) 12 &&
  Nat.ble (cellCnt g.c00 + cellCnt g.c01 + cellCnt g.c02) 5 &&
  Nat.ble (cellCnt g.c10 + cellCnt g.c11 + cellCnt g.c12) 5 &&
  Nat.ble (cellCnt g.c20 + cellCnt g.c21 + cellCnt g.c22) 5

private def rowSum (r : Nat × Nat × Nat) : Nat :=
  Nat.add (Nat.add (cellCnt r.1) (cellCnt r.2.1)) (cellCnt r.2.2)

private def validRows : List (Nat × Nat × Nat) :=
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 3, 0), (0, 3, 1), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 3, 0), (3, 3, 1)]

private def rowsOfSum : Nat → List (Nat × Nat × Nat)
  | 0 => [(0, 0, 0)]
  | 1 => [(0, 0, 1), (0, 1, 0), (1, 0, 0)]
  | 2 => [(0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 2, 0), (0, 3, 0), (1, 0, 1), (1, 1, 0), (2, 0, 0), (3, 0, 0)]
  | 3 => [(0, 1, 2), (0, 1, 3), (0, 2, 1), (0, 3, 1), (1, 0, 2), (1, 0, 3), (1, 1, 1), (1, 2, 0), (1, 3, 0), (2, 0, 1), (2, 1, 0), (3, 0, 1), (3, 1, 0)]
  | 4 => [(0, 2, 2), (0, 3, 3), (1, 1, 2), (1, 1, 3), (1, 2, 1), (1, 3, 1), (2, 0, 2), (2, 0, 3), (2, 1, 1), (2, 2, 0), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 3, 0)]
  | 5 => [(1, 2, 2), (1, 3, 3), (2, 1, 2), (2, 1, 3), (2, 2, 1), (3, 1, 2), (3, 1, 3), (3, 3, 1)]
  | _ => []

private def checkAllGrids (memKey : Nat → Bool) : Bool :=
  validRows.all fun r0 =>
    let s0 := rowSum r0
    validRows.all fun r1 =>
      let s1 := rowSum r1
      let s01 := Nat.add s0 s1
      if Nat.ble 7 s01 && Nat.ble s01 12 && compatRows r0 r1 then
        (rowsOfSum (Nat.sub (Nat.sub 12 s0) s1)).all fun r2 =>
          if Nat.ble (Nat.add (Nat.add (cellCnt r0.1) (cellCnt r1.1)) (cellCnt r2.1)) 5 &&
             Nat.ble (Nat.add (Nat.add (cellCnt r0.2.1) (cellCnt r1.2.1)) (cellCnt r2.2.1)) 5 &&
             Nat.ble (Nat.add (Nat.add (cellCnt r0.2.2) (cellCnt r1.2.2)) (cellCnt r2.2.2)) 5 &&
             compatRows r1 r2 then
            memKey (Grid.canonKey ⟨r0.1, r0.2.1, r0.2.2, r1.1, r1.2.1, r1.2.2, r2.1, r2.2.1, r2.2.2⟩)
          else true
      else true

private lemma mem_validRows {a b c : Nat} (ha : a < 4) (hb : b < 4) (hc : c < 4)
    (hv : validRow a b c = true) : (a, b, c) ∈ validRows := by
  have hall : ∀ x ∈ [0, 1, 2, 3], ∀ y ∈ [0, 1, 2, 3], ∀ z ∈ [0, 1, 2, 3],
      validRow x y z = true → (x, y, z) ∈ validRows := by decide
  have ha' : a ∈ [0, 1, 2, 3] := by interval_cases a <;> decide
  have hb' : b ∈ [0, 1, 2, 3] := by interval_cases b <;> decide
  have hc' : c ∈ [0, 1, 2, 3] := by interval_cases c <;> decide
  exact hall a ha' b hb' c hc' hv

private theorem validRows_in_rowsOfSum :
    validRows.all (fun r => decide (r ∈ rowsOfSum (rowSum r))) = true := rfl

private theorem validGrid_mem_of_checkAllGrids (memKey : Nat → Bool)
    (h : checkAllGrids memKey = true) (g : Grid) (hg : validGrid g = true) :
    memKey g.canonKey = true := by
  cases g with
  | mk c00 c10 c20 c01 c11 c21 c02 c12 c22 =>
    dsimp [validGrid] at hg
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hg
    rcases hg with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩,
      hr0⟩, hr1⟩, hr2⟩, hc01⟩, hc12⟩, htot⟩, hcol0⟩, hcol1⟩, hcol2⟩
    have mr0 : (c00, c10, c20) ∈ validRows := mem_validRows h0 h1 h2 hr0
    have mr1 : (c01, c11, c21) ∈ validRows := mem_validRows h3 h4 h5 hr1
    have mr2 : (c02, c12, c22) ∈ validRows := mem_validRows h6 h7 h8 hr2
    have hsum2 : rowSum (c02, c12, c22) ≤ 5 := by
      have := hr2
      simp only [validRow, Bool.and_eq_true, Nat.ble_eq] at this
      exact this.1
    have hsum01_lo : 7 ≤ rowSum (c00, c10, c20) + rowSum (c01, c11, c21) := by
      dsimp [rowSum] at hsum2 ⊢; omega
    have hsum01_hi : rowSum (c00, c10, c20) + rowSum (c01, c11, c21) ≤ 12 := by
      dsimp [rowSum]; omega
    have hsumEq : Nat.sub (Nat.sub 12 (rowSum (c00, c10, c20))) (rowSum (c01, c11, c21)) =
        rowSum (c02, c12, c22) := by
      dsimp [rowSum]; change (12 - _ - _) = _; omega
    have hmr2 : (c02, c12, c22) ∈ rowsOfSum (Nat.sub (Nat.sub 12 (rowSum (c00, c10, c20))) (rowSum (c01, c11, c21))) := by
      rw [hsumEq]
      exact decide_eq_true_eq.mp (List.all_eq_true.mp validRows_in_rowsOfSum _ mr2)
    have h_r0 := List.all_eq_true.mp h (c00, c10, c20) mr0
    have h_r1 := List.all_eq_true.mp h_r0 (c01, c11, c21) mr1
    have hcond1 : (Nat.ble 7 (Nat.add (rowSum (c00, c10, c20)) (rowSum (c01, c11, c21))) &&
        Nat.ble (Nat.add (rowSum (c00, c10, c20)) (rowSum (c01, c11, c21))) 12 &&
        compatRows (c00, c10, c20) (c01, c11, c21)) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq]
      exact ⟨⟨hsum01_lo, hsum01_hi⟩, hc01⟩
    dsimp only at h_r1
    simp only [hcond1, ↓reduceIte] at h_r1
    have h_r2 := List.all_eq_true.mp h_r1 (c02, c12, c22) hmr2
    have hcond2 : (Nat.ble (Nat.add (Nat.add (cellCnt c00) (cellCnt c01)) (cellCnt c02)) 5 &&
        Nat.ble (Nat.add (Nat.add (cellCnt c10) (cellCnt c11)) (cellCnt c12)) 5 &&
        Nat.ble (Nat.add (Nat.add (cellCnt c20) (cellCnt c21)) (cellCnt c22)) 5 &&
        compatRows (c01, c11, c21) (c02, c12, c22)) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq]
      exact ⟨⟨⟨hcol0, hcol1⟩, hcol2⟩, hc12⟩
    dsimp only at h_r2
    simp only [hcond2, ↓reduceIte] at h_r2
    exact h_r2

private inductive KeyTree : Type
  | leaf
  | node (k : Nat) (l r : KeyTree)

private def KeyTree.mem (x : Nat) : KeyTree → Bool
  | .leaf => false
  | .node k l r => if Nat.beq x k then true else if Nat.blt x k then l.mem x else r.mem x

private def KeyTree.toList : KeyTree → List Nat
  | .leaf => []
  | .node k l r => l.toList ++ [k] ++ r.toList

private lemma KeyTree.mem_implies_mem_toList (t : KeyTree) (x : Nat) (h : t.mem x = true) :
    x ∈ t.toList := by
  induction t with
  | leaf => simp [KeyTree.mem] at h
  | node k l r ihl ihr =>
    dsimp [KeyTree.mem, KeyTree.toList] at h ⊢
    split_ifs at h with heq hlt
    · simp [Nat.beq_eq.mp heq]
    · exact List.mem_append_left _ (List.mem_append_left _ (ihl h))
    · exact List.mem_append_right _ (ihr h)

private def symCoords (s : Nat) (x y : Fin 12 → ℝ) : (Fin 12 → ℝ) × (Fin 12 → ℝ) :=
  match s with
  | 0 => (x, y)
  | 1 => (fun i => 15 - x i, y)
  | 2 => (x, fun i => 15 - y i)
  | 3 => (fun i => 15 - x i, fun i => 15 - y i)
  | 4 => (y, x)
  | 5 => (fun i => 15 - y i, x)
  | 6 => (y, fun i => 15 - x i)
  | _ + 7 => (fun i => 15 - y i, fun i => 15 - x i)

private lemma symCoords_walls (s : Nat) {x y : Fin 12 → ℝ}
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15) :
    ∀ i, 0 ≤ (symCoords s x y).1 i ∧ (symCoords s x y).1 i ≤ 15 ∧
         0 ≤ (symCoords s x y).2 i ∧ (symCoords s x y).2 i ≤ 15 := by
  intro i
  obtain ⟨a, b, c, d⟩ := hw i
  rcases s with _ | _ | _ | _ | _ | _ | _ | s <;> simp only [symCoords] <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma symCoords_pairs (s : Nat) {x y : Fin 12 → ℝ}
    (hp : ∀ i j, i ≠ j → 34 < (x j - x i) ^ 2 + (y j - y i) ^ 2) :
    ∀ i j, i ≠ j →
      34 < ((symCoords s x y).1 j - (symCoords s x y).1 i) ^ 2 +
           ((symCoords s x y).2 j - (symCoords s x y).2 i) ^ 2 := by
  intro i j hij
  have h := hp i j hij
  rcases s with _ | _ | _ | _ | _ | _ | _ | s <;> simp only [symCoords] <;> nlinarith only [h]

private def RealizesGrid (g : Grid) (x y : Fin 12 → ℝ) : Prop :=
  ∃ e : Equiv.Perm (Fin 12), inBoxes (initBoxes g) (x ∘ e) (y ∘ e)

private def liftFinEquiv {m n : Nat} (σ : Fin m ≃ Fin n) : Fin (m + 1) ≃ Fin (n + 1) where
  toFun := Fin.cases 0 (fun k => (σ k).succ)
  invFun := Fin.cases 0 (fun k => (σ.symm k).succ)
  left_inv := Fin.cases (by simp) (fun k => by simp)
  right_inv := Fin.cases (by simp) (fun k => by simp)

private def swap01Equiv (n : Nat) : Fin (n + 2) ≃ Fin (n + 2) where
  toFun k := if k.val = 0 then ⟨1, by omega⟩ else if k.val = 1 then 0 else k
  invFun k := if k.val = 0 then ⟨1, by omega⟩ else if k.val = 1 then 0 else k
  left_inv k := by
    by_cases h0 : k.val = 0
    · simp [h0]; exact Fin.ext h0.symm
    · by_cases h1 : k.val = 1
      · simp [h1]; exact Fin.ext h1.symm
      · simp [h0, h1]
  right_inv k := by
    by_cases h0 : k.val = 0
    · simp [h0]; exact Fin.ext h0.symm
    · by_cases h1 : k.val = 1
      · simp [h1]; exact Fin.ext h1.symm
      · simp [h0, h1]

private lemma perm_exists_equiv {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ σ : Fin l₂.length ≃ Fin l₁.length, ∀ k : Fin l₂.length, l₂[k.val] = l₁[(σ k).val] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun k => Fin.elim0 k⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨liftFinEquiv σ, Fin.cases ?_ ?_⟩
    · simp [liftFinEquiv]
    · intro k; simp only [liftFinEquiv, Fin.val_succ, List.length_cons, List.getElem_cons_succ]; exact hσ k
  | swap x y l =>
    refine ⟨swap01Equiv l.length, fun k => ?_⟩
    by_cases h0 : k = 0
    · subst k
      rfl
    · by_cases h1 : k = 1
      · subst k
        rfl
      · have hv0 : k.val ≠ 0 := fun h => h0 (Fin.ext h)
        have hv1 : k.val ≠ 1 := fun h => h1 (Fin.ext h)
        have he : swap01Equiv l.length k = k := by
          change (if k.val = 0 then (1 : Fin (l.length + 2)) else if k.val = 1 then 0 else k) = k
          rw [ite_eq_right hv0, ite_eq_right hv1]
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k.val by omega)
        simp only [he, hm]
        rfl
  | trans _ _ ih1 ih2 =>
    obtain ⟨σ1, h1⟩ := ih1
    obtain ⟨σ2, h2⟩ := ih2
    exact ⟨σ2.trans σ1, fun k => (h2 k).trans (h1 (σ2 k))⟩

private lemma boxesOfList_get (L : List Box) (hL : L.length = 12) (i : Fin 12) :
    (boxesOfList L).get i.val = L[i.val]'(by omega) := by
  match L with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11] => fin_cases i <;> rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hL

private lemma list_perm_three_rev {α : Type*} (a b c : List α) :
    (a ++ b ++ c).Perm (c ++ b ++ a) := by
  have h1 : (a ++ b ++ c).Perm (c ++ (a ++ b)) := List.perm_append_comm
  have h2 : (a ++ b).Perm (b ++ a) := List.perm_append_comm
  simpa [List.append_assoc] using h1.trans (List.Perm.append_left c h2)

private lemma list_perm_swap_mid {α : Type*} (a b c d : List α) :
    (a ++ b ++ c ++ d).Perm (a ++ c ++ b ++ d) := by
  have h : (b ++ c).Perm (c ++ b) := List.perm_append_comm
  simpa [List.append_assoc] using ((List.Perm.append_left a h).append_right d)

private lemma list_perm_swapXY {α : Type*}
    (c00 c10 c20 c01 c11 c21 c02 c12 c22 : List α) :
    (c00 ++ c10 ++ c20 ++ c01 ++ c11 ++ c21 ++ c02 ++ c12 ++ c22).Perm
      (c00 ++ c01 ++ c02 ++ c10 ++ c11 ++ c12 ++ c20 ++ c21 ++ c22) := by
  have s1 := list_perm_swap_mid (c00 ++ c10) c20 c01 (c11 ++ c21 ++ c02 ++ c12 ++ c22)
  have s2 := list_perm_swap_mid c00 c10 c01 (c20 ++ c11 ++ c21 ++ c02 ++ c12 ++ c22)
  have s3 := list_perm_swap_mid (c00 ++ c01 ++ c10 ++ c20 ++ c11) c21 c02 (c12 ++ c22)
  have s4 : (c00 ++ c01 ++ c10 ++ c20 ++ c11 ++ c02 ++ c21 ++ c12 ++ c22).Perm
      (c00 ++ c01 ++ c10 ++ (c20 ++ c11) ++ c02 ++ (c21 ++ c12 ++ c22)) := by simp [List.append_assoc]
  have s4b := list_perm_swap_mid (c00 ++ c01 ++ c10) (c20 ++ c11) c02 (c21 ++ c12 ++ c22)
  have s5 := list_perm_swap_mid (c00 ++ c01) c10 c02 (c20 ++ c11 ++ c21 ++ c12 ++ c22)
  have s6 := list_perm_swap_mid (c00 ++ c01 ++ c02 ++ c10) c20 c11 (c21 ++ c12 ++ c22)
  have s7 : (c00 ++ c01 ++ c02 ++ c10 ++ c11 ++ c20 ++ c21 ++ c12 ++ c22).Perm
      (c00 ++ c01 ++ c02 ++ c10 ++ c11 ++ (c20 ++ c21) ++ c12 ++ c22) := by simp [List.append_assoc]
  have s8 := list_perm_swap_mid (c00 ++ c01 ++ c02 ++ c10 ++ c11) (c20 ++ c21) c12 c22
  simp only [List.append_assoc] at s1 s2 s3 s4 s4b s5 s6 s7 s8 ⊢
  exact (((((((s1.trans s2).trans s3).trans s4).trans s4b).trans s5).trans s6).trans s7).trans s8

private def flipXBox (b : Box) : Box := ⟨30000 - b.xhi, 30000 - b.xlo, b.ylo, b.yhi⟩
private def flipYBox (b : Box) : Box := ⟨b.xlo, b.xhi, 30000 - b.yhi, 30000 - b.ylo⟩
private def swapXYBox (b : Box) : Box := ⟨b.ylo, b.yhi, b.xlo, b.xhi⟩

private lemma inBox_flipX {b : Box} {x y : ℝ} (hb : b.xhi ≤ 30000) (hin : inBox b x y) :
    inBox (flipXBox b) (15 - x) y := by
  rcases hin with ⟨hx0, hx1, hy0, hy1⟩
  have hxlo : b.xlo ≤ 30000 := le_trans (by exact_mod_cast (show (b.xlo : ℝ) ≤ b.xhi by linarith)) hb
  have hQ : (Q : ℝ) = 2000 := by norm_num [Q]
  dsimp [inBox, flipXBox]
  rw [Nat.cast_sub hb, Nat.cast_sub hxlo, hQ]
  push_cast
  rw [hQ] at hx0 hx1
  refine ⟨by linarith, by linarith, hy0, hy1⟩

private lemma inBox_flipY {b : Box} {x y : ℝ} (hb : b.yhi ≤ 30000) (hin : inBox b x y) :
    inBox (flipYBox b) x (15 - y) := by
  rcases hin with ⟨hx0, hx1, hy0, hy1⟩
  have hylo : b.ylo ≤ 30000 := le_trans (by exact_mod_cast (show (b.ylo : ℝ) ≤ b.yhi by linarith)) hb
  have hQ : (Q : ℝ) = 2000 := by norm_num [Q]
  dsimp [inBox, flipYBox]
  rw [Nat.cast_sub hb, Nat.cast_sub hylo, hQ]
  push_cast
  rw [hQ] at hy0 hy1
  refine ⟨hx0, hx1, by linarith, by linarith⟩

private lemma inBox_swapXY {b : Box} {x y : ℝ} (hin : inBox b x y) :
    inBox (swapXYBox b) y x := ⟨hin.2.2.1, hin.2.2.2, hin.1, hin.2.1⟩

private lemma cellBoxes_le30000 (c r : Fin 3) {s : Nat} (hs : s < 4) :
    ∀ b ∈ cellBoxes c.val r.val s, b.xhi ≤ 30000 ∧ b.yhi ≤ 30000 := by
  fin_cases c <;> fin_cases r <;> interval_cases s <;> simp [cellBoxes, Q]

private lemma cellBoxes_length (c r : Nat) {s : Nat} (hs : s < 4) :
    (cellBoxes c r s).length = cellCnt s := by
  interval_cases s <;> rfl

private lemma cellBoxes_flipX (c r : Fin 3) {s : Nat} (hs : s < 4) :
    ((cellBoxes c.val r.val s).map flipXBox).Perm (cellBoxes (2 - c.val) r.val (flipD s)) := by
  fin_cases c <;> fin_cases r <;> interval_cases s <;> simp [cellBoxes, flipXBox, flipD, Q]
  all_goals exact List.Perm.swap _ _ []

private lemma cellBoxes_flipY (c r : Fin 3) {s : Nat} (hs : s < 4) :
    ((cellBoxes c.val r.val s).map flipYBox).Perm (cellBoxes c.val (2 - r.val) (flipD s)) := by
  fin_cases c <;> fin_cases r <;> interval_cases s <;> simp [cellBoxes, flipYBox, flipD, Q]

private lemma cellBoxes_swapXY (c r : Fin 3) {s : Nat} (hs : s < 4) :
    ((cellBoxes c.val r.val s).map swapXYBox).Perm (cellBoxes r.val c.val s) := by
  fin_cases c <;> fin_cases r <;> interval_cases s <;> simp [cellBoxes, swapXYBox, Q]
  all_goals exact List.Perm.swap _ _ []

private lemma initBoxesList_le30000 {g : Grid} (hg : g.inRange) :
    ∀ b ∈ initBoxesList g, b.xhi ≤ 30000 ∧ b.yhi ≤ 30000 := by
  rcases hg with ⟨h00, h10, h20, h01, h11, h21, h02, h12, h22⟩
  intro b hb
  simp only [initBoxesList, List.mem_append] at hb
  rcases hb with (((((((hb | hb) | hb) | hb) | hb) | hb) | hb) | hb) | hb
  · exact cellBoxes_le30000 0 0 h00 b hb
  · exact cellBoxes_le30000 1 0 h10 b hb
  · exact cellBoxes_le30000 2 0 h20 b hb
  · exact cellBoxes_le30000 0 1 h01 b hb
  · exact cellBoxes_le30000 1 1 h11 b hb
  · exact cellBoxes_le30000 2 1 h21 b hb
  · exact cellBoxes_le30000 0 2 h02 b hb
  · exact cellBoxes_le30000 1 2 h12 b hb
  · exact cellBoxes_le30000 2 2 h22 b hb

private lemma initBoxesList_length {g : Grid} (hg : g.inRange)
    (htot : cellCnt g.c00 + cellCnt g.c10 + cellCnt g.c20 +
      cellCnt g.c01 + cellCnt g.c11 + cellCnt g.c21 +
      cellCnt g.c02 + cellCnt g.c12 + cellCnt g.c22 = 12) :
    (initBoxesList g).length = 12 := by
  rcases hg with ⟨h00, h10, h20, h01, h11, h21, h02, h12, h22⟩
  simp only [initBoxesList, List.length_append,
    cellBoxes_length 0 0 h00, cellBoxes_length 1 0 h10, cellBoxes_length 2 0 h20,
    cellBoxes_length 0 1 h01, cellBoxes_length 1 1 h11, cellBoxes_length 2 1 h21,
    cellBoxes_length 0 2 h02, cellBoxes_length 1 2 h12, cellBoxes_length 2 2 h22]
  exact htot

private lemma cellCnt_flipD {s : Nat} (hs : s < 4) : cellCnt (flipD s) = cellCnt s := by
  interval_cases s <;> rfl

private lemma initBoxesList_flipX {g : Grid} (hg : g.inRange) :
    ((initBoxesList g).map flipXBox).Perm (initBoxesList g.flipX) := by
  rcases hg with ⟨h00, h10, h20, h01, h11, h21, h02, h12, h22⟩
  dsimp [initBoxesList, Grid.flipX]; simp only [List.map_append]
  have r0 := (list_perm_three_rev _ _ _).trans (((cellBoxes_flipX 2 0 h20).append (cellBoxes_flipX 1 0 h10)).append (cellBoxes_flipX 0 0 h00))
  have r1 := (list_perm_three_rev _ _ _).trans (((cellBoxes_flipX 2 1 h21).append (cellBoxes_flipX 1 1 h11)).append (cellBoxes_flipX 0 1 h01))
  have r2 := (list_perm_three_rev _ _ _).trans (((cellBoxes_flipX 2 2 h22).append (cellBoxes_flipX 1 2 h12)).append (cellBoxes_flipX 0 2 h02))
  simpa [List.append_assoc] using (r0.append r1).append r2

private lemma initBoxesList_flipY {g : Grid} (hg : g.inRange) :
    ((initBoxesList g).map flipYBox).Perm (initBoxesList g.flipY) := by
  rcases hg with ⟨h00, h10, h20, h01, h11, h21, h02, h12, h22⟩
  dsimp [initBoxesList, Grid.flipY]; simp only [List.map_append]
  have r0 := ((cellBoxes_flipY 0 0 h00).append (cellBoxes_flipY 1 0 h10)).append (cellBoxes_flipY 2 0 h20)
  have r1 := ((cellBoxes_flipY 0 1 h01).append (cellBoxes_flipY 1 1 h11)).append (cellBoxes_flipY 2 1 h21)
  have r2 := ((cellBoxes_flipY 0 2 h02).append (cellBoxes_flipY 1 2 h12)).append (cellBoxes_flipY 2 2 h22)
  have hrev := list_perm_three_rev
    ((cellBoxes 0 0 g.c00).map flipYBox ++ (cellBoxes 1 0 g.c10).map flipYBox ++ (cellBoxes 2 0 g.c20).map flipYBox)
    ((cellBoxes 0 1 g.c01).map flipYBox ++ (cellBoxes 1 1 g.c11).map flipYBox ++ (cellBoxes 2 1 g.c21).map flipYBox)
    ((cellBoxes 0 2 g.c02).map flipYBox ++ (cellBoxes 1 2 g.c12).map flipYBox ++ (cellBoxes 2 2 g.c22).map flipYBox)
  simpa [List.append_assoc] using hrev.trans ((r2.append r1).append r0)

private lemma initBoxesList_swapXY {g : Grid} (hg : g.inRange) :
    ((initBoxesList g).map swapXYBox).Perm (initBoxesList g.swapXY) := by
  rcases hg with ⟨h00, h10, h20, h01, h11, h21, h02, h12, h22⟩
  dsimp [initBoxesList, Grid.swapXY]; simp only [List.map_append]
  have hsw := list_perm_swapXY
    ((cellBoxes 0 0 g.c00).map swapXYBox) ((cellBoxes 1 0 g.c10).map swapXYBox) ((cellBoxes 2 0 g.c20).map swapXYBox)
    ((cellBoxes 0 1 g.c01).map swapXYBox) ((cellBoxes 1 1 g.c11).map swapXYBox) ((cellBoxes 2 1 g.c21).map swapXYBox)
    ((cellBoxes 0 2 g.c02).map swapXYBox) ((cellBoxes 1 2 g.c12).map swapXYBox) ((cellBoxes 2 2 g.c22).map swapXYBox)
  have hall :=
    ((((((((cellBoxes_swapXY 0 0 h00).append (cellBoxes_swapXY 0 1 h01)).append (cellBoxes_swapXY 0 2 h02)).append
      (cellBoxes_swapXY 1 0 h10)).append (cellBoxes_swapXY 1 1 h11)).append (cellBoxes_swapXY 1 2 h12)).append
      (cellBoxes_swapXY 2 0 h20)).append (cellBoxes_swapXY 2 1 h21)).append (cellBoxes_swapXY 2 2 h22)
  exact hsw.trans hall

private lemma realizesGrid_transport {g g' : Grid} {T : Box → Box} {tx ty : ℝ → ℝ → ℝ}
    (hL1 : (initBoxesList g).length = 12)
    (hperm : ((initBoxesList g).map T).Perm (initBoxesList g'))
    (hT : ∀ b ∈ initBoxesList g, ∀ u v : ℝ, inBox b u v → inBox (T b) (tx u v) (ty u v))
    {x y : Fin 12 → ℝ} (hr : RealizesGrid g x y) :
    RealizesGrid g' (fun i => tx (x i) (y i)) (fun i => ty (x i) (y i)) := by
  rcases hr with ⟨e, he⟩
  have hmap_len : ((initBoxesList g).map T).length = 12 := by simp [hL1]
  have hL2 : (initBoxesList g').length = 12 := by have := hperm.length_eq.symm; omega
  obtain ⟨σ, hσ⟩ := perm_exists_equiv hperm
  let σ12 : Equiv.Perm (Fin 12) :=
    ⟨fun k => ⟨(σ ⟨k.val, by omega⟩).val, by have := (σ ⟨k.val, by omega⟩).isLt; omega⟩,
     fun k => ⟨(σ.symm ⟨k.val, by omega⟩).val, by have := (σ.symm ⟨k.val, by omega⟩).isLt; omega⟩,
     fun k => by dsimp; simp only [Fin.eta, Equiv.symm_apply_apply],
     fun k => by dsimp; simp only [Fin.eta, Equiv.apply_symm_apply]⟩
  refine ⟨σ12.trans e, fun i => ?_⟩
  dsimp [initBoxes, Function.comp_def]
  rw [boxesOfList_get _ hL2 i, hσ ⟨i.val, by omega⟩]
  have hmap : ((initBoxesList g).map T)[(σ ⟨i.val, by omega⟩).val] =
      T ((initBoxesList g)[(σ12 i).val]'(by omega)) := by rw [List.getElem_map]; rfl
  rw [hmap]
  have hmem : (initBoxesList g)[(σ12 i).val]'(by omega) ∈ initBoxesList g := List.getElem_mem _
  have hbox_orig := he (σ12 i)
  rw [initBoxes, boxesOfList_get _ hL1 (σ12 i)] at hbox_orig
  exact hT _ hmem _ _ hbox_orig

private lemma total_flipX {g : Grid} (hg : g.inRange)
    (htot : cellCnt g.c00 + cellCnt g.c10 + cellCnt g.c20 +
      cellCnt g.c01 + cellCnt g.c11 + cellCnt g.c21 +
      cellCnt g.c02 + cellCnt g.c12 + cellCnt g.c22 = 12) :
    cellCnt g.flipX.c00 + cellCnt g.flipX.c10 + cellCnt g.flipX.c20 +
      cellCnt g.flipX.c01 + cellCnt g.flipX.c11 + cellCnt g.flipX.c21 +
      cellCnt g.flipX.c02 + cellCnt g.flipX.c12 + cellCnt g.flipX.c22 = 12 := by
  rcases hg with ⟨h00, h10, h20, h01, h11, h21, h02, h12, h22⟩
  dsimp [Grid.flipX]
  rw [cellCnt_flipD h20, cellCnt_flipD h10, cellCnt_flipD h00, cellCnt_flipD h21, cellCnt_flipD h11,
      cellCnt_flipD h01, cellCnt_flipD h22, cellCnt_flipD h12, cellCnt_flipD h02]
  omega

private theorem realizesGrid_sym {g : Grid} (hg : g.inRange)
    (htot : cellCnt g.c00 + cellCnt g.c10 + cellCnt g.c20 +
      cellCnt g.c01 + cellCnt g.c11 + cellCnt g.c21 +
      cellCnt g.c02 + cellCnt g.c12 + cellCnt g.c22 = 12)
    (s : Nat) {x y : Fin 12 → ℝ} (hr : RealizesGrid g x y) :
    RealizesGrid (g.sym s) (symCoords s x y).1 (symCoords s x y).2 := by
  have hL := initBoxesList_length hg htot
  have doFX := fun {g0 : Grid} (hg0 : g0.inRange) (hL0 : (initBoxesList g0).length = 12) {a b : Fin 12 → ℝ}
      (hr0 : RealizesGrid g0 a b) =>
    realizesGrid_transport (tx := fun u _ => 15 - u) (ty := fun _ v => v) hL0 (initBoxesList_flipX hg0)
      (fun blk hb _ _ hin => inBox_flipX (initBoxesList_le30000 hg0 blk hb).1 hin) hr0
  have doFY := fun {g0 : Grid} (hg0 : g0.inRange) (hL0 : (initBoxesList g0).length = 12) {a b : Fin 12 → ℝ}
      (hr0 : RealizesGrid g0 a b) =>
    realizesGrid_transport (tx := fun u _ => u) (ty := fun _ v => 15 - v) hL0 (initBoxesList_flipY hg0)
      (fun blk hb _ _ hin => inBox_flipY (initBoxesList_le30000 hg0 blk hb).2 hin) hr0
  have doSW := realizesGrid_transport (tx := fun _ v => v) (ty := fun u _ => u) hL (initBoxesList_swapXY hg)
    (fun _ _ _ _ hin => inBox_swapXY hin) hr
  have hgSW := Grid.swapXY_inRange hg
  have htotSW : cellCnt g.swapXY.c00 + cellCnt g.swapXY.c10 + cellCnt g.swapXY.c20 +
      cellCnt g.swapXY.c01 + cellCnt g.swapXY.c11 + cellCnt g.swapXY.c21 +
      cellCnt g.swapXY.c02 + cellCnt g.swapXY.c12 + cellCnt g.swapXY.c22 = 12 := by
    dsimp [Grid.swapXY]; omega
  have hLSW := initBoxesList_length hgSW htotSW
  rcases s with _ | _ | _ | _ | _ | _ | _ | s <;> simp only [Grid.sym, symCoords]
  · exact hr
  · exact doFX hg hL hr
  · exact doFY hg hL hr
  · exact doFY (Grid.flipX_inRange hg) (initBoxesList_length (Grid.flipX_inRange hg) (total_flipX hg htot)) (doFX hg hL hr)
  · exact doSW
  · exact doFX hgSW hLSW doSW
  · exact doFY hgSW hLSW doSW
  · exact doFY (Grid.flipX_inRange hgSW) (initBoxesList_length (Grid.flipX_inRange hgSW) (total_flipX hgSW htotSW)) (doFX hgSW hLSW doSW)

private noncomputable def thirdIdx (z : ℝ) : Fin 3 :=
  if z ≤ 5 then 0 else if z ≤ 10 then 1 else 2

private lemma thirdIdx_bounds {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 15) :
    5 * ((thirdIdx z).val : ℝ) ≤ z ∧ z ≤ 5 * ((thirdIdx z).val : ℝ) + 5 := by
  unfold thirdIdx
  split_ifs <;> exact ⟨by simp; linarith, by simp; linarith⟩

private lemma cell_card_le_two {x y : Fin 12 → ℝ}
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    (c r : Fin 3) :
    (Finset.univ.filter fun i => thirdIdx (x i) = c ∧ thirdIdx (y i) = r).card ≤ 2 := by
  by_contra! hgt
  let S := Finset.univ.filter fun i => thirdIdx (x i) = c ∧ thirdIdx (y i) = r
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card from hgt)
  have hb : ∀ i ∈ T, 5 * (c.val : ℝ) ≤ x i ∧ x i ≤ 5 * (c.val : ℝ) + 5 ∧
      5 * (r.val : ℝ) ≤ y i ∧ y i ≤ 5 * (r.val : ℝ) + 5 := by
    intro i hi
    have hm := (Finset.mem_filter.mp (hTS hi)).2
    have bx := thirdIdx_bounds ⟨(hw i).1, (hw i).2.1⟩
    have by' := thirdIdx_bounds ⟨(hw i).2.2.1, (hw i).2.2.2⟩
    rw [hm.1] at bx; rw [hm.2] at by'
    exact ⟨bx.1, bx.2, by'.1, by'.2⟩
  obtain ⟨i, hiT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hT1 : (T.erase i).card = 2 := by rw [Finset.card_erase_of_mem hiT, hTcard]
  obtain ⟨j, hjT1⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase i).card)
  have hij : j ≠ i := (Finset.mem_erase.mp hjT1).1
  have hjT : j ∈ T := (Finset.mem_erase.mp hjT1).2
  have hT2 : ((T.erase i).erase j).card = 1 := by rw [Finset.card_erase_of_mem hjT1, hT1]
  obtain ⟨k, hkT2⟩ := Finset.card_pos.mp (by omega : 0 < ((T.erase i).erase j).card)
  have hkj : k ≠ j := (Finset.mem_erase.mp hkT2).1
  have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hkT2).2).1
  have hkT : k ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hkT2).2).2
  have sep_x {a b : Fin 12} (ha : a ∈ T) (hb' : b ∈ T) (hab : a ≠ b) : 3 ≤ |x a - x b| := by
    have ba := hb a ha; have bb := hb b hb'
    have hdx : |x b - x a| ≤ 5 := by rw [abs_le]; constructor <;> linarith
    have hdy : |y b - y a| ≤ 5 := by rw [abs_le]; constructor <;> linarith
    simpa [abs_sub_comm] using (double_cell hdx hdy (hp a b hab)).1
  have d1 := sep_x hiT hjT hij.symm
  have d2 := sep_x hjT hkT hkj.symm
  have d3 := sep_x hiT hkT hki.symm
  have hxi := hb i hiT; have hxj := hb j hjT; have hxk := hb k hkT
  rw [le_abs'] at d1 d2 d3
  rcases d1 with d1 | d1 <;> rcases d2 with d2 | d2 <;> rcases d3 with d3 | d3 <;> linarith

private lemma double_cell_diag {x y : Fin 12 → ℝ} {i j : Fin 12} {a b : ℝ}
    (hi : a ≤ x i ∧ x i ≤ a + 5 ∧ b ≤ y i ∧ y i ≤ b + 5)
    (hj : a ≤ x j ∧ x j ≤ a + 5 ∧ b ≤ y j ∧ y j ≤ b + 5)
    (hsep : 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2) :
    ((x i ≤ a + 2 ∧ y i ≤ b + 2 ∧ a + 3 ≤ x j ∧ b + 3 ≤ y j) ∨
     (x j ≤ a + 2 ∧ y j ≤ b + 2 ∧ a + 3 ≤ x i ∧ b + 3 ≤ y i)) ∨
    ((x i ≤ a + 2 ∧ b + 3 ≤ y i ∧ a + 3 ≤ x j ∧ y j ≤ b + 2) ∨
     (x j ≤ a + 2 ∧ b + 3 ≤ y j ∧ a + 3 ≤ x i ∧ y i ≤ b + 2)) := by
  have hdx : |x j - x i| ≤ 5 := by rw [abs_le]; constructor <;> linarith
  have hdy : |y j - y i| ≤ 5 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨sx, sy⟩ := double_cell hdx hdy hsep
  rw [le_abs'] at sx sy
  rcases sx with sx | sx <;> rcases sy with sy | sy
  · left; right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · right; right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · right; left; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · left; left; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma no_L_triple_geom {px py qx qy rx ry : ℝ}
    (hpx : 3 ≤ px ∧ px ≤ 5) (hpy : 3 ≤ py ∧ py ≤ 5)
    (hqx : 5 ≤ qx ∧ qx ≤ 7) (hqy : 0 ≤ qy ∧ qy ≤ 2)
    (hrx : 0 ≤ rx ∧ rx ≤ 2) (hry : 5 ≤ ry ∧ ry ≤ 7)
    (hpq : 34 ≤ (qx - px) ^ 2 + (qy - py) ^ 2)
    (hpr : 34 ≤ (rx - px) ^ 2 + (ry - py) ^ 2) : False := by
  have qx2 := sq_span (a := qx) (b := px) (lo := px) (w := 7 - px) ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩
  have qy2 : (qy - py) ^ 2 ≤ py ^ 2 := by
    simpa using sq_span (a := qy) (b := py) (lo := 0) (w := py) ⟨hqy.1, by linarith⟩ ⟨by linarith, by linarith⟩
  have rx2 : (rx - px) ^ 2 ≤ px ^ 2 := by
    simpa using sq_span (a := rx) (b := px) (lo := 0) (w := px) ⟨hrx.1, by linarith⟩ ⟨by linarith, by linarith⟩
  have ry2 := sq_span (a := ry) (b := py) (lo := py) (w := 7 - py) ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩
  have bx : px ^ 2 + (7 - px) ^ 2 ≤ 29 := by
    nlinarith only [mul_nonneg (show 0 ≤ px - 3 by linarith) (show 0 ≤ 5 - px by linarith)]
  have by' : py ^ 2 + (7 - py) ^ 2 ≤ 29 := by
    nlinarith only [mul_nonneg (show 0 ≤ py - 3 by linarith) (show 0 ≤ 5 - py by linarith)]
  linarith

private lemma inBox_to_real {b : Box} {x y : ℝ} (h : inBox b x y) :
    (b.xlo : ℝ) / (Q : ℝ) ≤ x ∧ x ≤ (b.xhi : ℝ) / (Q : ℝ) ∧
    (b.ylo : ℝ) / (Q : ℝ) ≤ y ∧ y ≤ (b.yhi : ℝ) / (Q : ℝ) := by
  have hQ : (0 : ℝ) < (Q : ℝ) := by norm_num [Q]
  refine ⟨(div_le_iff₀ hQ).mpr ?_, (le_div_iff₀ hQ).mpr ?_,
          (div_le_iff₀ hQ).mpr ?_, (le_div_iff₀ hQ).mpr ?_⟩ <;> linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]

private lemma forall₂_two_mem {α β : Type*} {R : α → β → Prop} {ps : List α} {b0 b1 : β}
    (h : List.Forall₂ R ps [b0, b1]) : ∃ p0 p1, ps = [p0, p1] ∧ R p0 b0 ∧ R p1 b1 := by
  cases h with
  | cons h0 h => cases h with | cons h1 h2 => cases h2; exact ⟨_, _, rfl, h0, h1⟩

private lemma corner_of_cell_2 {c r : Fin 3} {x y : Fin 12 → ℝ} {ps : List (Fin 12)}
    (hf : List.Forall₂ (fun i b => inBox b (x i) (y i)) ps (cellBoxes c.val r.val 2)) :
    ∃ p0 p1 : Fin 12, ps = [p0, p1] ∧ p0 ≠ p1 ∧
      5 * (c.val : ℝ) ≤ x p0 ∧ x p0 ≤ 5 * (c.val : ℝ) + 2 ∧
      5 * (r.val : ℝ) ≤ y p0 ∧ y p0 ≤ 5 * (r.val : ℝ) + 2 ∧
      5 * (c.val : ℝ) + 3 ≤ x p1 ∧ x p1 ≤ 5 * (c.val : ℝ) + 5 ∧
      5 * (r.val : ℝ) + 3 ≤ y p1 ∧ y p1 ≤ 5 * (r.val : ℝ) + 5 := by
  dsimp [cellBoxes] at hf
  obtain ⟨p0, p1, hps, h0, h1⟩ := forall₂_two_mem hf
  have b0 := inBox_to_real h0; have b1 := inBox_to_real h1
  dsimp [Q] at b0 b1; push_cast at b0 b1
  have hne : p0 ≠ p1 := by rintro rfl; linarith [b0.2.1, b1.1]
  refine ⟨p0, p1, hps, hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [b0.1, b0.2.1, b0.2.2.1, b0.2.2.2, b1.1, b1.2.1, b1.2.2.1, b1.2.2.2]

private lemma corner_of_cell_3 {c r : Fin 3} {x y : Fin 12 → ℝ} {ps : List (Fin 12)}
    (hf : List.Forall₂ (fun i b => inBox b (x i) (y i)) ps (cellBoxes c.val r.val 3)) :
    ∃ p0 p1 : Fin 12, ps = [p0, p1] ∧ p0 ≠ p1 ∧
      5 * (c.val : ℝ) ≤ x p0 ∧ x p0 ≤ 5 * (c.val : ℝ) + 2 ∧
      5 * (r.val : ℝ) + 3 ≤ y p0 ∧ y p0 ≤ 5 * (r.val : ℝ) + 5 ∧
      5 * (c.val : ℝ) + 3 ≤ x p1 ∧ x p1 ≤ 5 * (c.val : ℝ) + 5 ∧
      5 * (r.val : ℝ) ≤ y p1 ∧ y p1 ≤ 5 * (r.val : ℝ) + 2 := by
  dsimp [cellBoxes] at hf
  obtain ⟨p0, p1, hps, h0, h1⟩ := forall₂_two_mem hf
  have b0 := inBox_to_real h0; have b1 := inBox_to_real h1
  dsimp [Q] at b0 b1; push_cast at b0 b1
  have hne : p0 ≠ p1 := by rintro rfl; linarith [b0.2.1, b1.1]
  refine ⟨p0, p1, hps, hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [b0.1, b0.2.1, b0.2.2.1, b0.2.2.2, b1.1, b1.2.1, b1.2.2.1, b1.2.2.2]

private lemma corner_conflict_cells {x y : Fin 12 → ℝ}
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    {i j : Fin 12} (hdisj : i ≠ j) {ax bx : ℝ}
    (hxi : |x i - ax| ≤ 2) (hyi : |y i - bx| ≤ 2) (hxj : |x j - ax| ≤ 2) (hyj : |y j - bx| ≤ 2) : False := by
  linarith [corner_conflict hxi hyi hxj hyj, hp j i hdisj.symm]

private structure CellInfo (x y : Fin 12 → ℝ) (c r : Fin 3) where
  s : Nat
  s_lt : s < 4
  ps : List (Fin 12)
  nodup : ps.Nodup
  mem_iff : ∀ i : Fin 12, i ∈ ps ↔ thirdIdx (x i) = c ∧ thirdIdx (y i) = r
  realizes : List.Forall₂ (fun i b => inBox b (x i) (y i)) ps (cellBoxes c.val r.val s)

private lemma cellInfo_len {x y : Fin 12 → ℝ} {c r : Fin 3} (info : CellInfo x y c r) :
    info.ps.length = cellCnt info.s := by
  rw [info.realizes.length_eq, cellBoxes_length c.val r.val info.s_lt]

private lemma cellInfo_card {x y : Fin 12 → ℝ} {c r : Fin 3} (info : CellInfo x y c r) :
    cellCnt info.s = (Finset.univ.filter fun i => thirdIdx (x i) = c ∧ thirdIdx (y i) = r).card := by
  rw [← cellInfo_len info, ← List.toFinset_card_of_nodup info.nodup]
  congr 1; ext i; simp [info.mem_iff]

private theorem classifyCell {x y : Fin 12 → ℝ}
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    (c r : Fin 3) : Nonempty (CellInfo x y c r) := by
  classical
  let S := Finset.univ.filter fun i => thirdIdx (x i) = c ∧ thirdIdx (y i) = r
  have hle : S.card ≤ 2 := cell_card_le_two hw hp c r
  by_cases h0 : S.card = 0
  · have hEmpty : ∀ i, ¬ (thirdIdx (x i) = c ∧ thirdIdx (y i) = r) := fun i hi => by
      have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [Finset.card_eq_zero.mp h0] at this
      exact Finset.notMem_empty i this
    exact ⟨⟨0, by decide, [], List.nodup_nil, fun i => by simp [hEmpty i], List.Forall₂.nil⟩⟩
  · by_cases h1 : S.card = 1
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      have hiS : i ∈ S := hi ▸ Finset.mem_singleton_self i
      have hmem := (Finset.mem_filter.mp hiS).2
      have hiff : ∀ k, k ∈ [i] ↔ thirdIdx (x k) = c ∧ thirdIdx (y k) = r := fun k => by
        constructor
        · intro hk; simp only [List.mem_singleton] at hk; subst hk; exact hmem
        · intro hk; have hmemS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩; rw [hi, Finset.mem_singleton] at hmemS; simp [hmemS]
      have bx := thirdIdx_bounds ⟨(hw i).1, (hw i).2.1⟩
      have by' := thirdIdx_bounds ⟨(hw i).2.2.1, (hw i).2.2.2⟩
      rw [hmem.1] at bx; rw [hmem.2] at by'
      have hin : inBox ⟨5 * c.val * Q, 5 * c.val * Q + 10000, 5 * r.val * Q, 5 * r.val * Q + 10000⟩ (x i) (y i) := by
        dsimp [inBox, Q]; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [bx.1, bx.2, by'.1, by'.2]
      exact ⟨⟨1, by decide, [i], List.nodup_singleton i, hiff, List.Forall₂.cons hin List.Forall₂.nil⟩⟩
    · have h2 : S.card = 2 := by omega
      obtain ⟨i, j, hij, hS⟩ := Finset.card_eq_two.mp h2
      have hmi := (Finset.mem_filter.mp (hS ▸ Finset.mem_insert_self i {j})).2
      have hmj := (Finset.mem_filter.mp (hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j))).2
      have bxi := thirdIdx_bounds ⟨(hw i).1, (hw i).2.1⟩
      have byi := thirdIdx_bounds ⟨(hw i).2.2.1, (hw i).2.2.2⟩
      have bxj := thirdIdx_bounds ⟨(hw j).1, (hw j).2.1⟩
      have byj := thirdIdx_bounds ⟨(hw j).2.2.1, (hw j).2.2.2⟩
      rw [hmi.1] at bxi; rw [hmi.2] at byi; rw [hmj.1] at bxj; rw [hmj.2] at byj
      have hdiag := double_cell_diag ⟨bxi.1, bxi.2, byi.1, byi.2⟩ ⟨bxj.1, bxj.2, byj.1, byj.2⟩ (hp i j hij)
      have hiff_ij : ∀ k, k ∈ [i, j] ↔ thirdIdx (x k) = c ∧ thirdIdx (y k) = r := fun k => by
        constructor
        · intro hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> assumption
        · intro hk; have hmemS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩; rw [hS, Finset.mem_insert, Finset.mem_singleton] at hmemS; simpa using hmemS
      have hiff_ji : ∀ k, k ∈ [j, i] ↔ thirdIdx (x k) = c ∧ thirdIdx (y k) = r := fun k => by
        simpa [or_comm] using hiff_ij k
      have hnodup_ij : ([i, j] : List (Fin 12)).Nodup := by simp [hij]
      have hnodup_ji : ([j, i] : List (Fin 12)).Nodup := by simp [hij.symm]
      by_cases h2case : (x i ≤ 5 * (c.val : ℝ) + 2 ∧ y i ≤ 5 * (r.val : ℝ) + 2 ∧
          5 * (c.val : ℝ) + 3 ≤ x j ∧ 5 * (r.val : ℝ) + 3 ≤ y j) ∨
          (x j ≤ 5 * (c.val : ℝ) + 2 ∧ y j ≤ 5 * (r.val : ℝ) + 2 ∧
          5 * (c.val : ℝ) + 3 ≤ x i ∧ 5 * (r.val : ℝ) + 3 ≤ y i)
      · by_cases hij_ord : x i ≤ 5 * (c.val : ℝ) + 2 ∧ y i ≤ 5 * (r.val : ℝ) + 2 ∧
            5 * (c.val : ℝ) + 3 ≤ x j ∧ 5 * (r.val : ℝ) + 3 ≤ y j
        · refine ⟨⟨2, by decide, [i, j], hnodup_ij, hiff_ij, List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)⟩⟩
          · dsimp [inBox, cellBoxes, Q]; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [bxi.1, byi.1, hij_ord.1, hij_ord.2.1]
          · dsimp [inBox, cellBoxes, Q]; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [bxj.2, byj.2, hij_ord.2.2.1, hij_ord.2.2.2]
        · have hji_ord := h2case.resolve_left hij_ord
          refine ⟨⟨2, by decide, [j, i], hnodup_ji, hiff_ji, List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)⟩⟩
          · dsimp [inBox, cellBoxes, Q]; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [bxj.1, byj.1, hji_ord.1, hji_ord.2.1]
          · dsimp [inBox, cellBoxes, Q]; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [bxi.2, byi.2, hji_ord.2.2.1, hji_ord.2.2.2]
      · have h3case := hdiag.resolve_left h2case
        by_cases hij_ord : x i ≤ 5 * (c.val : ℝ) + 2 ∧ 5 * (r.val : ℝ) + 3 ≤ y i ∧
            5 * (c.val : ℝ) + 3 ≤ x j ∧ y j ≤ 5 * (r.val : ℝ) + 2
        · refine ⟨⟨3, by decide, [i, j], hnodup_ij, hiff_ij, List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)⟩⟩
          · dsimp [inBox, cellBoxes, Q]; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [bxi.1, byi.2, hij_ord.1, hij_ord.2.1]
          · dsimp [inBox, cellBoxes, Q]; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [bxj.2, byj.1, hij_ord.2.2.1, hij_ord.2.2.2]
        · have hji_ord := h3case.resolve_left hij_ord
          refine ⟨⟨3, by decide, [j, i], hnodup_ji, hiff_ji, List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)⟩⟩
          · dsimp [inBox, cellBoxes, Q]; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [bxj.1, byj.2, hji_ord.1, hji_ord.2.1]
          · dsimp [inBox, cellBoxes, Q]; push_cast; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [bxi.2, byi.1, hji_ord.2.2.1, hji_ord.2.2.2]

private lemma disjoint_cellInfos {x y : Fin 12 → ℝ} {c1 r1 c2 r2 : Fin 3}
    (hdiff : (c1, r1) ≠ (c2, r2)) (i1 : CellInfo x y c1 r1) (i2 : CellInfo x y c2 r2) :
    List.Disjoint i1.ps i2.ps := fun k hk1 hk2 => by
  have m1 := (i1.mem_iff k).mp hk1; have m2 := (i2.mem_iff k).mp hk2
  exact hdiff (Prod.ext (m1.1.symm.trans m2.1) (m1.2.symm.trans m2.2))

private lemma cellInfo_disj_pt {x y : Fin 12 → ℝ} {c1 r1 c2 r2 : Fin 3}
    (hdiff : (c1, r1) ≠ (c2, r2)) (i1 : CellInfo x y c1 r1) (i2 : CellInfo x y c2 r2)
    {p q : Fin 12} (hp : p ∈ i1.ps) (hq : q ∈ i2.ps) : p ≠ q := by
  rintro rfl; exact disjoint_cellInfos hdiff i1 i2 hp hq

private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp

private lemma row_sum_eq {x y : Fin 12 → ℝ} (r : Fin 3)
    (i0 : CellInfo x y 0 r) (i1 : CellInfo x y 1 r) (i2 : CellInfo x y 2 r) :
    cellCnt i0.s + cellCnt i1.s + cellCnt i2.s = (Finset.univ.filter fun i => thirdIdx (y i) = r).card := by
  rw [cellInfo_card i0, cellInfo_card i1, cellInfo_card i2]
  have hpart : (Finset.univ.filter fun i => thirdIdx (y i) = r) =
      (Finset.univ.filter fun i => thirdIdx (x i) = 0 ∧ thirdIdx (y i) = r) ∪
      (Finset.univ.filter fun i => thirdIdx (x i) = 1 ∧ thirdIdx (y i) = r) ∪
      (Finset.univ.filter fun i => thirdIdx (x i) = 2 ∧ thirdIdx (y i) = r) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hr; rcases fin3_cases (thirdIdx (x i)) with h | h | h
      · left; left; exact ⟨h, hr⟩
      · left; right; exact ⟨h, hr⟩
      · right; exact ⟨h, hr⟩
    · rintro ((⟨_, hr⟩ | ⟨_, hr⟩) | ⟨_, hr⟩) <;> exact hr
  rw [hpart, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · rw [Finset.disjoint_left]; intro i ha hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha.1] at hb; exact absurd hb.1 (by decide)
  · rw [Finset.disjoint_left]; intro i ha hb; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases ha with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rw [hx] at hb <;> exact absurd hb.1 (by decide)

private lemma col_sum_eq {x y : Fin 12 → ℝ} (c : Fin 3)
    (i0 : CellInfo x y c 0) (i1 : CellInfo x y c 1) (i2 : CellInfo x y c 2) :
    cellCnt i0.s + cellCnt i1.s + cellCnt i2.s = (Finset.univ.filter fun i => thirdIdx (x i) = c).card := by
  rw [cellInfo_card i0, cellInfo_card i1, cellInfo_card i2]
  have hpart : (Finset.univ.filter fun i => thirdIdx (x i) = c) =
      (Finset.univ.filter fun i => thirdIdx (x i) = c ∧ thirdIdx (y i) = 0) ∪
      (Finset.univ.filter fun i => thirdIdx (x i) = c ∧ thirdIdx (y i) = 1) ∪
      (Finset.univ.filter fun i => thirdIdx (x i) = c ∧ thirdIdx (y i) = 2) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hc; rcases fin3_cases (thirdIdx (y i)) with h | h | h
      · left; left; exact ⟨hc, h⟩
      · left; right; exact ⟨hc, h⟩
      · right; exact ⟨hc, h⟩
    · rintro ((⟨hc, _⟩ | ⟨hc, _⟩) | ⟨hc, _⟩) <;> exact hc
  rw [hpart, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · rw [Finset.disjoint_left]; intro i ha hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha.2] at hb; exact absurd hb.2 (by decide)
  · rw [Finset.disjoint_left]; intro i ha hb; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases ha with ⟨_, hy⟩ | ⟨_, hy⟩ <;> rw [hy] at hb <;> exact absurd hb.2 (by decide)

private lemma horiz_no_conflict {x y : Fin 12 → ℝ}
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    {c r : Fin 3} (hc : c.val + 1 < 3) (iL : CellInfo x y c r) (iR : CellInfo x y ⟨c.val + 1, hc⟩ r) :
    ¬ ((iL.s = 2 ∧ iR.s = 3) ∨ (iL.s = 3 ∧ iR.s = 2)) := by
  have hdiff : (c, r) ≠ (⟨c.val + 1, hc⟩, r) := by
    intro h; have := congrArg (fun p : Fin 3 × Fin 3 => p.1.val) h; dsimp at this; omega
  rintro (⟨hsL, hsR⟩ | ⟨hsL, hsR⟩)
  · have hfL := iL.realizes; rw [hsL] at hfL; have hfR := iR.realizes; rw [hsR] at hfR
    obtain ⟨_, pL, hpsL, _, _, _, _, _, hxL1, hxL2, hyL1, hyL2⟩ := corner_of_cell_2 hfL
    obtain ⟨pR, _, hpsR, _, hxR1, hxR2, hyR1, hyR2, _, _, _, _⟩ := corner_of_cell_3 hfR
    have hne := cellInfo_disj_pt (p := pL) (q := pR) hdiff iL iR (by simp [hpsL]) (by simp [hpsR])
    have hc1 : ((⟨c.val + 1, hc⟩ : Fin 3).val : ℝ) = (c.val : ℝ) + 1 := by simp
    rw [hc1] at hxR1 hxR2
    exact corner_conflict_cells hp hne (ax := 5 * (c.val : ℝ) + 5) (bx := 5 * (r.val : ℝ) + 5)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  · have hfL := iL.realizes; rw [hsL] at hfL; have hfR := iR.realizes; rw [hsR] at hfR
    obtain ⟨_, pL, hpsL, _, _, _, _, _, hxL1, hxL2, hyL1, hyL2⟩ := corner_of_cell_3 hfL
    obtain ⟨pR, _, hpsR, _, hxR1, hxR2, hyR1, hyR2, _, _, _, _⟩ := corner_of_cell_2 hfR
    have hne := cellInfo_disj_pt (p := pL) (q := pR) hdiff iL iR (by simp [hpsL]) (by simp [hpsR])
    have hc1 : ((⟨c.val + 1, hc⟩ : Fin 3).val : ℝ) = (c.val : ℝ) + 1 := by simp
    rw [hc1] at hxR1 hxR2
    exact corner_conflict_cells hp hne (ax := 5 * (c.val : ℝ) + 5) (bx := 5 * (r.val : ℝ))
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma vert_no_conflict {x y : Fin 12 → ℝ}
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    {c r : Fin 3} (hr : r.val + 1 < 3) (iB : CellInfo x y c r) (iT : CellInfo x y c ⟨r.val + 1, hr⟩) :
    ¬ ((iB.s = 2 ∧ iT.s = 3) ∨ (iB.s = 3 ∧ iT.s = 2)) := by
  have hdiff : (c, r) ≠ (c, ⟨r.val + 1, hr⟩) := by
    intro h; have := congrArg (fun p : Fin 3 × Fin 3 => p.2.val) h; dsimp at this; omega
  rintro (⟨hsB, hsT⟩ | ⟨hsB, hsT⟩)
  · have hfB := iB.realizes; rw [hsB] at hfB; have hfT := iT.realizes; rw [hsT] at hfT
    obtain ⟨_, pB, hpsB, _, _, _, _, _, hxB1, hxB2, hyB1, hyB2⟩ := corner_of_cell_2 hfB
    obtain ⟨_, pT, hpsT, _, _, _, _, _, hxT1, hxT2, hyT1, hyT2⟩ := corner_of_cell_3 hfT
    have hne := cellInfo_disj_pt (p := pB) (q := pT) hdiff iB iT (by simp [hpsB]) (by simp [hpsT])
    have hr1 : ((⟨r.val + 1, hr⟩ : Fin 3).val : ℝ) = (r.val : ℝ) + 1 := by simp
    rw [hr1] at hyT1 hyT2
    exact corner_conflict_cells hp hne (ax := 5 * (c.val : ℝ) + 5) (bx := 5 * (r.val : ℝ) + 5)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  · have hfB := iB.realizes; rw [hsB] at hfB; have hfT := iT.realizes; rw [hsT] at hfT
    obtain ⟨pB, _, hpsB, _, hxB1, hxB2, hyB1, hyB2, _, _, _, _⟩ := corner_of_cell_3 hfB
    obtain ⟨pT, _, hpsT, _, hxT1, hxT2, hyT1, hyT2, _, _, _, _⟩ := corner_of_cell_2 hfT
    have hne := cellInfo_disj_pt (p := pB) (q := pT) hdiff iB iT (by simp [hpsB]) (by simp [hpsT])
    have hr1 : ((⟨r.val + 1, hr⟩ : Fin 3).val : ℝ) = (r.val : ℝ) + 1 := by simp
    rw [hr1] at hyT1 hyT2
    exact corner_conflict_cells hp hne (ax := 5 * (c.val : ℝ)) (bx := 5 * (r.val : ℝ) + 5)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma diag2_no_conflict {x y : Fin 12 → ℝ}
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    {c r : Fin 3} (hc : c.val + 1 < 3) (hr : r.val + 1 < 3)
    (iBL : CellInfo x y c r) (iTR : CellInfo x y ⟨c.val + 1, hc⟩ ⟨r.val + 1, hr⟩) :
    ¬ (iBL.s = 2 ∧ iTR.s = 2) := by
  have hdiff : (c, r) ≠ (⟨c.val + 1, hc⟩, ⟨r.val + 1, hr⟩) := by
    intro h; have := congrArg (fun p : Fin 3 × Fin 3 => p.1.val) h; dsimp at this; omega
  rintro ⟨hsBL, hsTR⟩
  have hfBL := iBL.realizes; rw [hsBL] at hfBL; have hfTR := iTR.realizes; rw [hsTR] at hfTR
  obtain ⟨_, pBL, hpsBL, _, _, _, _, _, hxBL1, hxBL2, hyBL1, hyBL2⟩ := corner_of_cell_2 hfBL
  obtain ⟨pTR, _, hpsTR, _, hxTR1, hxTR2, hyTR1, hyTR2, _, _, _, _⟩ := corner_of_cell_2 hfTR
  have hne := cellInfo_disj_pt (p := pBL) (q := pTR) hdiff iBL iTR (by simp [hpsBL]) (by simp [hpsTR])
  have hc1 : ((⟨c.val + 1, hc⟩ : Fin 3).val : ℝ) = (c.val : ℝ) + 1 := by simp
  have hr1 : ((⟨r.val + 1, hr⟩ : Fin 3).val : ℝ) = (r.val : ℝ) + 1 := by simp
  rw [hc1] at hxTR1 hxTR2; rw [hr1] at hyTR1 hyTR2
  exact corner_conflict_cells hp hne (ax := 5 * (c.val : ℝ) + 5) (bx := 5 * (r.val : ℝ) + 5)
    (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma diag3_no_conflict {x y : Fin 12 → ℝ}
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    {c r : Fin 3} (hc : c.val + 1 < 3) (hr : r.val + 1 < 3)
    (iBR : CellInfo x y ⟨c.val + 1, hc⟩ r) (iTL : CellInfo x y c ⟨r.val + 1, hr⟩) :
    ¬ (iBR.s = 3 ∧ iTL.s = 3) := by
  have hdiff : (⟨c.val + 1, hc⟩, r) ≠ (c, ⟨r.val + 1, hr⟩) := by
    intro h; have := congrArg (fun p : Fin 3 × Fin 3 => p.1.val) h; dsimp at this; omega
  rintro ⟨hsBR, hsTL⟩
  have hfBR := iBR.realizes; rw [hsBR] at hfBR; have hfTL := iTL.realizes; rw [hsTL] at hfTL
  obtain ⟨pBR, _, hpsBR, _, hxBR1, hxBR2, hyBR1, hyBR2, _, _, _, _⟩ := corner_of_cell_3 hfBR
  obtain ⟨_, pTL, hpsTL, _, _, _, _, _, hxTL1, hxTL2, hyTL1, hyTL2⟩ := corner_of_cell_3 hfTL
  have hne := cellInfo_disj_pt (p := pBR) (q := pTL) hdiff iBR iTL (by simp [hpsBR]) (by simp [hpsTL])
  have hc1 : ((⟨c.val + 1, hc⟩ : Fin 3).val : ℝ) = (c.val : ℝ) + 1 := by simp
  have hr1 : ((⟨r.val + 1, hr⟩ : Fin 3).val : ℝ) = (r.val : ℝ) + 1 := by simp
  rw [hc1] at hxBR1 hxBR2; rw [hr1] at hyTL1 hyTL2
  exact corner_conflict_cells hp hne (ax := 5 * (c.val : ℝ) + 5) (bx := 5 * (r.val : ℝ) + 5)
    (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma no_L_triple_combinatorial {a b c d : Nat}
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4)
    (h1 : ¬ ((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)))
    (h2 : ¬ ((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2)))
    (h3 : ¬ ((a = 2 ∧ c = 3) ∨ (a = 3 ∧ c = 2)))
    (h4 : ¬ ((b = 2 ∧ d = 3) ∨ (b = 3 ∧ d = 2)))
    (h5 : ¬ (a = 2 ∧ d = 2)) (h6 : ¬ (b = 3 ∧ c = 3))
    (h7 : ¬ (a = 2 ∧ b = 2 ∧ c = 2)) (h8 : ¬ (d = 2 ∧ b = 2 ∧ c = 2))
    (h9 : ¬ (b = 3 ∧ a = 3 ∧ d = 3)) (h10 : ¬ (c = 3 ∧ a = 3 ∧ d = 3)) :
    (if 2 ≤ a then 1 else 0) + (if 2 ≤ b then 1 else 0) +
      (if 2 ≤ c then 1 else 0) + (if 2 ≤ d then 1 else 0) ≤ 2 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> simp_all

private lemma no_L_triple_block {x y : Fin 12 → ℝ}
    (hp : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2)
    {c r : Fin 3} (hc : c.val + 1 < 3) (hr : r.val + 1 < 3)
    (i00 : CellInfo x y c r) (i10 : CellInfo x y ⟨c.val + 1, hc⟩ r)
    (i01 : CellInfo x y c ⟨r.val + 1, hr⟩) (i11 : CellInfo x y ⟨c.val + 1, hc⟩ ⟨r.val + 1, hr⟩) :
    (if 2 ≤ i00.s then 1 else 0) + (if 2 ≤ i10.s then 1 else 0) +
      (if 2 ≤ i01.s then 1 else 0) + (if 2 ≤ i11.s then 1 else 0) ≤ 2 := by
  have hc1 : ((⟨c.val + 1, hc⟩ : Fin 3).val : ℝ) = (c.val : ℝ) + 1 := by simp
  have hr1 : ((⟨r.val + 1, hr⟩ : Fin 3).val : ℝ) = (r.val : ℝ) + 1 := by simp
  have hd_00_10_01 : ¬ (i00.s = 2 ∧ i10.s = 2 ∧ i01.s = 2) := by
    rintro ⟨s00, s10, s01⟩
    have f00 := i00.realizes; rw [s00] at f00; have f10 := i10.realizes; rw [s10] at f10; have f01 := i01.realizes; rw [s01] at f01
    obtain ⟨_, p, hpp_s, _, _, _, _, _, px1, px2, py1, py2⟩ := corner_of_cell_2 f00
    obtain ⟨q, _, hqq_s, _, qx1, qx2, qy1, qy2, _, _, _, _⟩ := corner_of_cell_2 f10
    obtain ⟨t, _, hrr_s, _, rx1, rx2, ry1, ry2, _, _, _, _⟩ := corner_of_cell_2 f01
    rw [hc1] at qx1 qx2; rw [hr1] at ry1 ry2
    have hpq := cellInfo_disj_pt (p := p) (q := q) (by intro h; have := congrArg (fun z : Fin 3 × Fin 3 => z.1.val) h; dsimp at this; omega) i00 i10 (by simp [hpp_s]) (by simp [hqq_s])
    have hpr := cellInfo_disj_pt (p := p) (q := t) (by intro h; have := congrArg (fun z : Fin 3 × Fin 3 => z.2.val) h; dsimp at this; omega) i00 i01 (by simp [hpp_s]) (by simp [hrr_s])
    exact no_L_triple_geom (px := x p - 5 * (c.val : ℝ)) (py := y p - 5 * (r.val : ℝ))
      (qx := x q - 5 * (c.val : ℝ)) (qy := y q - 5 * (r.val : ℝ))
      (rx := x t - 5 * (c.val : ℝ)) (ry := y t - 5 * (r.val : ℝ))
      ⟨by linarith only [px1], by linarith only [px2]⟩ ⟨by linarith only [py1], by linarith only [py2]⟩
      ⟨by linarith only [qx1], by linarith only [qx2]⟩ ⟨by linarith only [qy1], by linarith only [qy2]⟩
      ⟨by linarith only [rx1], by linarith only [rx2]⟩ ⟨by linarith only [ry1], by linarith only [ry2]⟩
      (by nlinarith only [hp p q hpq]) (by nlinarith only [hp p t hpr])
  have hd_11_10_01 : ¬ (i11.s = 2 ∧ i10.s = 2 ∧ i01.s = 2) := by
    rintro ⟨s11, s10, s01⟩
    have f11 := i11.realizes; rw [s11] at f11; have f10 := i10.realizes; rw [s10] at f10; have f01 := i01.realizes; rw [s01] at f01
    obtain ⟨p, _, hpp_s, _, px1, px2, py1, py2, _, _, _, _⟩ := corner_of_cell_2 f11
    obtain ⟨_, q, hqq_s, _, _, _, _, _, qx1, qx2, qy1, qy2⟩ := corner_of_cell_2 f10
    obtain ⟨_, t, hrr_s, _, _, _, _, _, rx1, rx2, ry1, ry2⟩ := corner_of_cell_2 f01
    rw [hc1] at px1 px2 qx1 qx2; rw [hr1] at py1 py2 ry1 ry2
    have hpq := cellInfo_disj_pt (p := p) (q := q) (by intro h; have := congrArg (fun z : Fin 3 × Fin 3 => z.2.val) h; dsimp at this; omega) i11 i10 (by simp [hpp_s]) (by simp [hqq_s])
    have hpr := cellInfo_disj_pt (p := p) (q := t) (by intro h; have := congrArg (fun z : Fin 3 × Fin 3 => z.1.val) h; dsimp at this; omega) i11 i01 (by simp [hpp_s]) (by simp [hrr_s])
    exact no_L_triple_geom (px := 5 * (c.val : ℝ) + 10 - x p) (py := 5 * (r.val : ℝ) + 10 - y p)
      (qx := 5 * (c.val : ℝ) + 10 - x t) (qy := 5 * (r.val : ℝ) + 10 - y t)
      (rx := 5 * (c.val : ℝ) + 10 - x q) (ry := 5 * (r.val : ℝ) + 10 - y q)
      ⟨by linarith only [px2], by linarith only [px1]⟩ ⟨by linarith only [py2], by linarith only [py1]⟩
      ⟨by linarith only [rx2], by linarith only [rx1]⟩ ⟨by linarith only [ry2], by linarith only [ry1]⟩
      ⟨by linarith only [qx2], by linarith only [qx1]⟩ ⟨by linarith only [qy2], by linarith only [qy1]⟩
      (by nlinarith only [hp p t hpr]) (by nlinarith only [hp p q hpq])
  have hd_10_00_11 : ¬ (i10.s = 3 ∧ i00.s = 3 ∧ i11.s = 3) := by
    rintro ⟨s10, s00, s11⟩
    have f10 := i10.realizes; rw [s10] at f10; have f00 := i00.realizes; rw [s00] at f00; have f11 := i11.realizes; rw [s11] at f11
    obtain ⟨p, _, hpp_s, _, px1, px2, py1, py2, _, _, _, _⟩ := corner_of_cell_3 f10
    obtain ⟨_, q, hqq_s, _, _, _, _, _, qx1, qx2, qy1, qy2⟩ := corner_of_cell_3 f00
    obtain ⟨_, t, hrr_s, _, _, _, _, _, rx1, rx2, ry1, ry2⟩ := corner_of_cell_3 f11
    rw [hc1] at px1 px2 rx1 rx2; rw [hr1] at ry1 ry2
    have hpq := cellInfo_disj_pt (p := p) (q := q) (by intro h; have := congrArg (fun z : Fin 3 × Fin 3 => z.1.val) h; dsimp at this; omega) i10 i00 (by simp [hpp_s]) (by simp [hqq_s])
    have hpr := cellInfo_disj_pt (p := p) (q := t) (by intro h; have := congrArg (fun z : Fin 3 × Fin 3 => z.2.val) h; dsimp at this; omega) i10 i11 (by simp [hpp_s]) (by simp [hrr_s])
    exact no_L_triple_geom (px := 5 * (c.val : ℝ) + 10 - x p) (py := y p - 5 * (r.val : ℝ))
      (qx := 5 * (c.val : ℝ) + 10 - x q) (qy := y q - 5 * (r.val : ℝ))
      (rx := 5 * (c.val : ℝ) + 10 - x t) (ry := y t - 5 * (r.val : ℝ))
      ⟨by linarith only [px2], by linarith only [px1]⟩ ⟨by linarith only [py1], by linarith only [py2]⟩
      ⟨by linarith only [qx2], by linarith only [qx1]⟩ ⟨by linarith only [qy1], by linarith only [qy2]⟩
      ⟨by linarith only [rx2], by linarith only [rx1]⟩ ⟨by linarith only [ry1], by linarith only [ry2]⟩
      (by nlinarith only [hp p q hpq]) (by nlinarith only [hp p t hpr])
  have hd_01_00_11 : ¬ (i01.s = 3 ∧ i00.s = 3 ∧ i11.s = 3) := by
    rintro ⟨s01, s00, s11⟩
    have f01 := i01.realizes; rw [s01] at f01; have f00 := i00.realizes; rw [s00] at f00; have f11 := i11.realizes; rw [s11] at f11
    obtain ⟨_, p, hpp_s, _, _, _, _, _, px1, px2, py1, py2⟩ := corner_of_cell_3 f01
    obtain ⟨q, _, hqq_s, _, qx1, qx2, qy1, qy2, _, _, _, _⟩ := corner_of_cell_3 f00
    obtain ⟨t, _, hrr_s, _, rx1, rx2, ry1, ry2, _, _, _, _⟩ := corner_of_cell_3 f11
    rw [hc1] at rx1 rx2; rw [hr1] at py1 py2 ry1 ry2
    have hpq := cellInfo_disj_pt (p := p) (q := q) (by intro h; have := congrArg (fun z : Fin 3 × Fin 3 => z.2.val) h; dsimp at this; omega) i01 i00 (by simp [hpp_s]) (by simp [hqq_s])
    have hpr := cellInfo_disj_pt (p := p) (q := t) (by intro h; have := congrArg (fun z : Fin 3 × Fin 3 => z.1.val) h; dsimp at this; omega) i01 i11 (by simp [hpp_s]) (by simp [hrr_s])
    exact no_L_triple_geom (px := x p - 5 * (c.val : ℝ)) (py := 5 * (r.val : ℝ) + 10 - y p)
      (qx := x t - 5 * (c.val : ℝ)) (qy := 5 * (r.val : ℝ) + 10 - y t)
      (rx := x q - 5 * (c.val : ℝ)) (ry := 5 * (r.val : ℝ) + 10 - y q)
      ⟨by linarith only [px1], by linarith only [px2]⟩ ⟨by linarith only [py2], by linarith only [py1]⟩
      ⟨by linarith only [rx1], by linarith only [rx2]⟩ ⟨by linarith only [ry2], by linarith only [ry1]⟩
      ⟨by linarith only [qx1], by linarith only [qx2]⟩ ⟨by linarith only [qy2], by linarith only [qy1]⟩
      (by nlinarith only [hp p t hpr]) (by nlinarith only [hp p q hpq])
  exact no_L_triple_combinatorial i00.s_lt i10.s_lt i01.s_lt i11.s_lt
    (horiz_no_conflict hp hc i00 i10) (horiz_no_conflict hp hc i01 i11)
    (vert_no_conflict hp hr i00 i01) (vert_no_conflict hp hr i10 i11)
    (diag2_no_conflict hp hc hr i00 i11) (diag3_no_conflict hp hc hr i10 i01)
    hd_00_10_01 hd_11_10_01 hd_10_00_11 hd_01_00_11

private lemma validRow_of_props {a b c : Nat}
    (hsum : cellCnt a + cellCnt b + cellCnt c ≤ 5)
    (hab : ¬ ((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)))
    (hbc : ¬ ((b = 2 ∧ c = 3) ∨ (b = 3 ∧ c = 2))) :
    validRow a b c = true := by
  dsimp [validRow]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, nat_beq_false, Nat.ble_eq]
  simp only [not_or, not_and_or] at hab hbc
  exact ⟨hsum, ⟨⟨⟨hab.1, hab.2⟩, hbc.1⟩, hbc.2⟩⟩

private lemma compatRows_of_props {a0 b0 c0 a1 b1 c1 : Nat}
    (v0 : ¬ ((a0 = 2 ∧ a1 = 3) ∨ (a0 = 3 ∧ a1 = 2)))
    (v1 : ¬ ((b0 = 2 ∧ b1 = 3) ∨ (b0 = 3 ∧ b1 = 2)))
    (v2 : ¬ ((c0 = 2 ∧ c1 = 3) ∨ (c0 = 3 ∧ c1 = 2)))
    (d2a : ¬ (a0 = 2 ∧ b1 = 2)) (d2b : ¬ (b0 = 2 ∧ c1 = 2))
    (d3a : ¬ (b0 = 3 ∧ a1 = 3)) (d3b : ¬ (c0 = 3 ∧ b1 = 3))
    (l0 : (if 2 ≤ a0 then 1 else 0) + (if 2 ≤ b0 then 1 else 0) +
      (if 2 ≤ a1 then 1 else 0) + (if 2 ≤ b1 then 1 else 0) ≤ 2)
    (l1 : (if 2 ≤ b0 then 1 else 0) + (if 2 ≤ c0 then 1 else 0) +
      (if 2 ≤ b1 then 1 else 0) + (if 2 ≤ c1 then 1 else 0) ≤ 2) :
    compatRows (a0, b0, c0) (a1, b1, c1) = true := by
  dsimp [compatRows]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, nat_beq_false, Nat.ble_eq]
  simp only [not_or, not_and_or] at v0 v1 v2 d2a d2b d3a d3b
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0.1, v0.2⟩, v1.1⟩, v1.2⟩, v2.1⟩, v2.2⟩, d2a⟩, d2b⟩, d3a⟩, d3b⟩, by simpa only [Nat.add_assoc] using l0, by simpa only [Nat.add_assoc] using l1⟩

private lemma forall₂_append {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h1 : List.Forall₂ R l₁ r₁) (h2 : List.Forall₂ R l₂ r₂) : List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h1 with | nil => simpa using h2 | cons hab _ ih => exact List.Forall₂.cons hab ih

private lemma nodup_append_disjoint {α : Type*} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : List.Disjoint l₁ l₂) : (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h2
  | cons a t ih =>
    rcases List.nodup_cons.mp h1 with ⟨ha, ht⟩
    refine List.nodup_cons.mpr ⟨?_, ih ht fun k hk => hd (List.mem_cons_of_mem a hk)⟩
    intro hmem; rcases List.mem_append.mp hmem with hat | hal2
    · exact ha hat
    · exact hd (List.Mem.head t) hal2

private lemma nodup_cell_append {x y : Fin 12 → ℝ} {l : List (Fin 12)} {S : List (Fin 3 × Fin 3)}
    (hl : l.Nodup ∧ ∀ k ∈ l, (thirdIdx (x k), thirdIdx (y k)) ∈ S)
    {c r : Fin 3} (info : CellInfo x y c r) (hnot : (c, r) ∉ S) :
    (l ++ info.ps).Nodup ∧ ∀ k ∈ l ++ info.ps, (thirdIdx (x k), thirdIdx (y k)) ∈ (c, r) :: S := by
  refine ⟨nodup_append_disjoint hl.1 info.nodup (fun k hkl hkinfo => ?_), fun k hk => ?_⟩
  · have hkS := hl.2 k hkl; have hkcr := (info.mem_iff k).mp hkinfo
    rw [hkcr.1, hkcr.2] at hkS; exact hnot hkS
  · rcases List.mem_append.mp hk with hkl | hkinfo
    · exact List.mem_cons_of_mem _ (hl.2 k hkl)
    · have hkcr := (info.mem_iff k).mp hkinfo; rw [hkcr.1, hkcr.2]; exact List.Mem.head S

private lemma forall₂_getElem {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (k : Nat) (hk1 : k < l₁.length) (hk2 : k < l₂.length) :
    R l₁[k] l₂[k] := by
  induction h generalizing k with
  | nil => simp at hk1
  | cons hab _ ih => cases k with | zero => exact hab | succ m => exact ih m (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)

private theorem extract_valid_grid (x y : Fin 12 → ℝ)
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (hp : ∀ i j, i ≠ j → 34 < (x j - x i) ^ 2 + (y j - y i) ^ 2) :
    ∃ g : Grid, validGrid g = true ∧ g.inRange ∧ RealizesGrid g x y := by
  have hp0 : ∀ i j, i ≠ j → 34 ≤ (x j - x i) ^ 2 + (y j - y i) ^ 2 := fun i j h => (hp i j h).le
  by_cases hcol : ∃ c : Fin 3, 6 ≤ (Finset.univ.filter fun i => thirdIdx (x i) = c).card
  · obtain ⟨c, hc⟩ := hcol
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hc
    exfalso
    refine six_in_strip_false hScard (a := 5 * (c.val : ℝ)) (fun i hi => ?_) (fun i _ => ⟨(hw i).2.2.1, (hw i).2.2.2⟩) hp
    have bx := thirdIdx_bounds ⟨(hw i).1, (hw i).2.1⟩
    rw [(Finset.mem_filter.mp (hSsub hi)).2] at bx
    exact ⟨bx.1, by linarith [bx.2]⟩
  by_cases hrow : ∃ r : Fin 3, 6 ≤ (Finset.univ.filter fun i => thirdIdx (y i) = r).card
  · obtain ⟨r, hr⟩ := hrow
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hr
    exfalso
    refine six_in_strip_false (x := y) (y := x) hScard (a := 5 * (r.val : ℝ)) (fun i hi => ?_)
      (fun i _ => ⟨(hw i).1, (hw i).2.1⟩) (fun i j hij => by nlinarith only [hp i j hij])
    have by' := thirdIdx_bounds ⟨(hw i).2.2.1, (hw i).2.2.2⟩
    rw [(Finset.mem_filter.mp (hSsub hi)).2] at by'
    exact ⟨by'.1, by linarith [by'.2]⟩
  push Not at hcol hrow
  have hcol_le : ∀ c : Fin 3, (Finset.univ.filter fun i => thirdIdx (x i) = c).card ≤ 5 :=
    fun c => Nat.lt_succ_iff.mp (hcol c)
  have hrow_le : ∀ r : Fin 3, (Finset.univ.filter fun i => thirdIdx (y i) = r).card ≤ 5 :=
    fun r => Nat.lt_succ_iff.mp (hrow r)
  obtain ⟨i00⟩ := classifyCell hw hp0 0 0
  obtain ⟨i10⟩ := classifyCell hw hp0 1 0
  obtain ⟨i20⟩ := classifyCell hw hp0 2 0
  obtain ⟨i01⟩ := classifyCell hw hp0 0 1
  obtain ⟨i11⟩ := classifyCell hw hp0 1 1
  obtain ⟨i21⟩ := classifyCell hw hp0 2 1
  obtain ⟨i02⟩ := classifyCell hw hp0 0 2
  obtain ⟨i12⟩ := classifyCell hw hp0 1 2
  obtain ⟨i22⟩ := classifyCell hw hp0 2 2
  let g : Grid := ⟨i00.s, i10.s, i20.s, i01.s, i11.s, i21.s, i02.s, i12.s, i22.s⟩
  have hg_range : g.inRange :=
    ⟨i00.s_lt, i10.s_lt, i20.s_lt, i01.s_lt, i11.s_lt, i21.s_lt, i02.s_lt, i12.s_lt, i22.s_lt⟩
  have htot : cellCnt i00.s + cellCnt i10.s + cellCnt i20.s +
      cellCnt i01.s + cellCnt i11.s + cellCnt i21.s +
      cellCnt i02.s + cellCnt i12.s + cellCnt i22.s = 12 := by
    have hpart : (Finset.univ : Finset (Fin 12)) =
        (Finset.univ.filter fun i => thirdIdx (y i) = 0) ∪
        (Finset.univ.filter fun i => thirdIdx (y i) = 1) ∪
        (Finset.univ.filter fun i => thirdIdx (y i) = 2) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases fin3_cases (thirdIdx (y i)) with h | h | h
      · left; left; exact h
      · left; right; exact h
      · right; exact h
    have r0e := row_sum_eq 0 i00 i10 i20
    have r1e := row_sum_eq 1 i01 i11 i21
    have r2e := row_sum_eq 2 i02 i12 i22
    have hdisj1 : Disjoint (Finset.univ.filter fun i : Fin 12 => thirdIdx (y i) = 0)
        (Finset.univ.filter fun i : Fin 12 => thirdIdx (y i) = 1) := by
      rw [Finset.disjoint_left]; intro i ha hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rw [ha] at hb; exact absurd hb (by decide)
    have hdisj2 : Disjoint ((Finset.univ.filter fun i : Fin 12 => thirdIdx (y i) = 0) ∪
        (Finset.univ.filter fun i : Fin 12 => thirdIdx (y i) = 1))
        (Finset.univ.filter fun i : Fin 12 => thirdIdx (y i) = 2) := by
      rw [Finset.disjoint_left]; intro i ha hb; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rcases ha with h0 | h1
      · rw [h0] at hb; exact absurd hb (by decide)
      · rw [h1] at hb; exact absurd hb (by decide)
    have hsum : ((Finset.univ.filter fun i : Fin 12 => thirdIdx (y i) = 0) ∪
        (Finset.univ.filter fun i : Fin 12 => thirdIdx (y i) = 1) ∪
        (Finset.univ.filter fun i : Fin 12 => thirdIdx (y i) = 2)).card = 12 := by rw [← hpart]; simp
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at hsum
    omega
  have hvalid : validGrid g = true := by
    dsimp [validGrid, g]
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨i00.s_lt, i10.s_lt⟩, i20.s_lt⟩, i01.s_lt⟩, i11.s_lt⟩, i21.s_lt⟩,
      i02.s_lt⟩, i12.s_lt⟩, i22.s_lt⟩,
      validRow_of_props (by rw [row_sum_eq 0 i00 i10 i20]; exact hrow_le 0)
        (horiz_no_conflict hp0 (c := 0) (r := 0) (by decide) i00 i10)
        (horiz_no_conflict hp0 (c := 1) (r := 0) (by decide) i10 i20)⟩,
      validRow_of_props (by rw [row_sum_eq 1 i01 i11 i21]; exact hrow_le 1)
        (horiz_no_conflict hp0 (c := 0) (r := 1) (by decide) i01 i11)
        (horiz_no_conflict hp0 (c := 1) (r := 1) (by decide) i11 i21)⟩,
      validRow_of_props (by rw [row_sum_eq 2 i02 i12 i22]; exact hrow_le 2)
        (horiz_no_conflict hp0 (c := 0) (r := 2) (by decide) i02 i12)
        (horiz_no_conflict hp0 (c := 1) (r := 2) (by decide) i12 i22)⟩,
      compatRows_of_props
        (vert_no_conflict hp0 (c := 0) (r := 0) (by decide) i00 i01)
        (vert_no_conflict hp0 (c := 1) (r := 0) (by decide) i10 i11)
        (vert_no_conflict hp0 (c := 2) (r := 0) (by decide) i20 i21)
        (diag2_no_conflict hp0 (c := 0) (r := 0) (by decide) (by decide) i00 i11)
        (diag2_no_conflict hp0 (c := 1) (r := 0) (by decide) (by decide) i10 i21)
        (diag3_no_conflict hp0 (c := 0) (r := 0) (by decide) (by decide) i10 i01)
        (diag3_no_conflict hp0 (c := 1) (r := 0) (by decide) (by decide) i20 i11)
        (no_L_triple_block hp0 (c := 0) (r := 0) (by decide) (by decide) i00 i10 i01 i11)
        (no_L_triple_block hp0 (c := 1) (r := 0) (by decide) (by decide) i10 i20 i11 i21)⟩,
      compatRows_of_props
        (vert_no_conflict hp0 (c := 0) (r := 1) (by decide) i01 i02)
        (vert_no_conflict hp0 (c := 1) (r := 1) (by decide) i11 i12)
        (vert_no_conflict hp0 (c := 2) (r := 1) (by decide) i21 i22)
        (diag2_no_conflict hp0 (c := 0) (r := 1) (by decide) (by decide) i01 i12)
        (diag2_no_conflict hp0 (c := 1) (r := 1) (by decide) (by decide) i11 i22)
        (diag3_no_conflict hp0 (c := 0) (r := 1) (by decide) (by decide) i11 i02)
        (diag3_no_conflict hp0 (c := 1) (r := 1) (by decide) (by decide) i21 i12)
        (no_L_triple_block hp0 (c := 0) (r := 1) (by decide) (by decide) i01 i11 i02 i12)
        (no_L_triple_block hp0 (c := 1) (r := 1) (by decide) (by decide) i11 i21 i12 i22)⟩,
      htot⟩,
      by rw [col_sum_eq 0 i00 i01 i02]; exact hcol_le 0⟩,
      by rw [col_sum_eq 1 i10 i11 i12]; exact hcol_le 1⟩,
      by rw [col_sum_eq 2 i20 i21 i22]; exact hcol_le 2⟩
  let psAll := i00.ps ++ i10.ps ++ i20.ps ++ i01.ps ++ i11.ps ++ i21.ps ++ i02.ps ++ i12.ps ++ i22.ps
  have hfor : List.Forall₂ (fun i b => inBox b (x i) (y i)) psAll (initBoxesList g) := by
    dsimp [psAll, initBoxesList, g]
    exact forall₂_append (forall₂_append (forall₂_append (forall₂_append (forall₂_append
      (forall₂_append (forall₂_append (forall₂_append i00.realizes i10.realizes)
        i20.realizes) i01.realizes) i11.realizes) i21.realizes) i02.realizes)
      i12.realizes) i22.realizes
  have hpsLen : psAll.length = 12 := by rw [hfor.length_eq]; exact initBoxesList_length hg_range htot
  have hnodup : psAll.Nodup := by
    have h0 : i00.ps.Nodup ∧ ∀ k ∈ i00.ps, (thirdIdx (x k), thirdIdx (y k)) ∈ [(0, 0)] :=
      ⟨i00.nodup, fun k hk => by have hm := (i00.mem_iff k).mp hk; rw [hm.1, hm.2]; exact List.Mem.head []⟩
    exact (nodup_cell_append (nodup_cell_append (nodup_cell_append (nodup_cell_append
      (nodup_cell_append (nodup_cell_append (nodup_cell_append (nodup_cell_append h0 i10 (by decide))
        i20 (by decide)) i01 (by decide)) i11 (by decide)) i21 (by decide)) i02 (by decide))
        i12 (by decide)) i22 (by decide)).1
  let getPt : Fin 12 → Fin 12 := fun k => psAll[k.val]'(by omega)
  have hinj : Function.Injective getPt := fun a b hab => by
    have hi : (⟨a.val, by omega⟩ : Fin psAll.length) = ⟨b.val, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp hnodup hab
    exact Fin.ext (congrArg (Fin.val : Fin psAll.length → ℕ) hi)
  let e := Equiv.ofBijective getPt ((Fintype.bijective_iff_injective_and_card getPt).2 ⟨hinj, rfl⟩)
  refine ⟨g, hvalid, hg_range, e, fun i => ?_⟩
  have hL := initBoxesList_length hg_range htot
  dsimp [initBoxes, Function.comp_def]
  rw [boxesOfList_get _ hL i]
  exact forall₂_getElem hfor i.val (by omega) (by omega)

/-! ## 5. Compressed Certificate Batches and Key Coverage -/

private def checkEntry (e : Nat × List Nat) : Bool :=
  match checkStream 5000 (initBoxes (decodeKey e.1)) (0, e.2) with
  | some (0, []) => true
  | _ => false

private lemma checkEntry_sound (e : Nat × List Nat) (h : checkEntry e = true) :
    checkStream 5000 (initBoxes (decodeKey e.1)) (0, e.2) = some (0, []) := by
  unfold checkEntry at h
  generalize checkStream 5000 (initBoxes (decodeKey e.1)) (0, e.2) = out at h ⊢
  rcases out with _ | ⟨cur, rest⟩
  · cases h
  · cases cur with
    | zero =>
      cases rest with
      | nil => rfl
      | cons _ _ => cases h
    | succ _ => cases h

private def batch_0 : List (Nat × List Nat) := [
  (95861, [0x5353f44ce6240631881c5f29b00ec9a6007a6e96040085529574cc2775d35353f350c210032, 0xbd2a722b18c623c0e6350c22408d1c0696c1a660d824a500351b06b5a668d222408d1a4c2, 0x48d1d3d0f21c06d04679a894d9c5a668d304a51f3d0f204679a840db56a0036d5a7c03b269d, 0x6b5a668d29400d46c1ad608d00717ca9802f4aa59c5a769923489505353f0707aa8dd39653f, 0x5969801daaa56687f417aceac80e897fc16feaab8b46d5414d4c12d77ddd7481c1eaaa96db0, 0x44d121a463400e6240693d0ed350c26c1a6351b06992244c634fce62406918c6207370a6c02, 0x6c1a660d8247d1d3d0ed351b06991f3d0f204968a840cf9aa0033e6a7c025969d009dea725b, 0x699221d1504fc1d392a39651d44ce638c62100322408d1c0620c94d474f43c87004968a8a50, 0x4fd1f474f43c8ed38cd42cc741a4400b410009b06991f3d0ed38cd40c8106c1a6350620c9b0, 0x38c62100321c0620c870041304a500351dd6c1ad699a3351dd6c1ad3401d596a6007e9a9659, 0x3b4d41c0620c9b0350706c930775d2074e4aaa5038c6917c5d1003d0c82d040026b5a33b4e6, 0x80da62897fc17e92ab9f5d26c9ad68d2d47d1d3d0ed350b304002775b26b5a3474e30c810, 0x6c1a6351b06993f48913398701a463350626c1a64fd2244c701a53f18d3f1a4631881d97e9b, 0x351b0699225413f075fea8c020369d006efa72291a4f43b4d46c1a64891318d3f240693b4d4, 0x1a463041b06993f3b4d41a5b0698ed040d46c1a6040d46c1a6040d46c1a6351b0698d46c1a6, 0x188320413f350741a5b06993f488ed18c10351b06993f4886918d3f1a4636c1a64fd223b4d4, 0x699a3351dd6c1ad07759a98017d6a58b45f174400f42d040f43b4d4040026c1a6488324fc63, 0x1c0620c870188321c032188321c0104c129351dd6c1ad699a3351dd6c1ad699a3351dd6c1ad, 0x2cc10009dd6b5a338c32008620c870775ad68d304a50004002775ad68ce30c8021881000832, 0x188321c130775d2075feaaa71688ed38cc30c82d04002398c3188400c9a3400f21c0024c129, 0xc8704c1dd6b5a338c70188020c870188321c0020c8620c8700c8620c870188321c0620c870, 0x474f238c32008d41c0620c9dd6c9b06b5a34c0d41c002775b26b5a34c032009dd6b5a338c62, 0x4fc701a53f18c324fc6918c62076bca6c01e2e989711f474f43b4d430cb3009dd6d1b26b5a3, 0x18c100093f1a4103b4d40c9b06993f489133987018c62350326c1a64fd2244c701a46318832, 0x68ce30080eafa970078ba74018d29c9c5a3688ed38cd40b4106c1a6489003b4d46c1a64fd13, 0x2cc701883200a0d775ad68d301c032189601c062835dd6b5a3474f21c130835dd6b5a3775ad, 0xc80230e0d80ddd6b5a354130474f238c701001000832008c318832835dd6b5a35411d3c8e3, 0x30d50474f2234705413030c02835dd6b5a338c400c8620400230c328360374d50474f21c062, 0x40020c80230cc21883200a0d80ddd74dad68d505351d3c8e3234701001000832008c218832, 0x10010008c30c802835dd6b5a338cc330862100325414d474f22347000a0d80dd368d5053530, 0x82e9704001eca95008320087018832008c330a0d80ddd74dad68d5053530474f238cc223470, 0x474f22347018a0d80ddd74dad68d505353023470608c330a0d775ad68d505351d3c8e31000b, 0x835dd6b5a3609505351d38c1068c023083230ce62346c0532da64017369830cc2189825414d, 0x30cc20c8e6188022408d0c80733e9a83603609505351d83603775d36b5a3609505353030cc2, 0x398631881e2b29b5414d4760d80dd35414d4c010608c330802835dd6b5a35414d474e304002, 0x74d504c182835dd67d9d8a46c1a4f03b4e6308c339cf03b4121a29e00527a74014129c904e7, 0x5182a84020504003306a81d347d505351d8a46c1a40c89aa002bd3a7e0d80e0d5414d47603, 0xbdaa2835ff74e4d39c741c950535234891d3d0741c13d3c95004a25a89505367169da64b11f, 0x7854a980128ea5008400c8741c80d10ea49352239ce61d0725414d4fc74078c7a8d5053412, 0x351a65412c4a4c2350184bea88360374e0d775a79c59f350d202a79a9e7169da64b1296c1ad, 0x835df775ad60d82835dd8a46c3c0ed39ce62408d1d06c1a4631893f2408d1b0693b4c21d072, 0x2406c3c0ed39ce630890234d41d0726c9a65414d4b129308d477db40517eaa60d7fdfd4a610, 0x4c8e62408d188745801850eaca25ff07894aae7d6b5a7699324c210835dd0784aaaa0d8ac62, 0x6991f39ce61b06918c622408d1b06960d823d0f269d834b1296c1ad699824b0f43c98369d34, 0x308e730cc239890234321b014a7e9900516a604002c5ca5c06ff2960400150e9596db06b5a7, 0x46ca74011429c8a46c1a4631881e47a9b0083230cc239ce6188022408d0c8070529a008c3, 0xa7e2b188f03b4e7398c32408d1b06918cf03b4e7398c21b06930cf03b4e7398f03b4126c69e, 0x47c147c6a100814032fba81836099f6751d30cc28ac63188902346c1a40ca9ea00081402b52, 0x791aa8d5053412a6ea28b4695414d4f523474f43c8741c95004a3fa89509c5a66092c60da7, 0x3480ab9ea79c5a76992c4a5b06b41e3eea600434a94020d032008620c8740336ca92594fc74, 0x6d1b277c1478ea9775df904e6350d218874699505352c4a4d4348185f6a877ddd69e7167cd4, 0x326aa835fd8422b3c0ed39ce61b06918c622408d1b06918c621d06c1a5503c0ed4b129350d2, 0x3c8f47f5344c81862aaca25ff078f8aae2b3d0f21d072541344c9298420d7f5dd6d1b28401e, 0x5353f4d12c4a4902346c1a4623d0747fdfd6c1ad69da6609504d12c4a5837fdb06b5a76991f, 0x1bb3a68c3308e730cc2398321b01496e9900484a600ae429701bc1a58011c6958ac7218d50, 0x49f7a78010b29d00420a72291b069188e7240630793ba6cc20d03230ce7398620d09023432, 0x32f7a81dd3099d60d8247d1d67cc38a46c1a4621b00cb52a030c020500acca9f8acf03b4c2, 0xa8d3d540129dea29651d3986c1a4741c950534f404a53a89509c5a76992c47c1486ea100814, 0x6b5a769a5b6c1ad69da6489231ac780dc4400c10ab8030c8341d0720331ba92594fc740793a, 0x8a46c1a46239c6c9c5a76991f474f23b5836092c67d9d47d1d30cc29c5a76992960d824b1b0, 0x174340b4028b46396d234893f4f51f474e7398698ac63188e7398902346c1a46239c63914c3, 0x6c1a76992348a7169da64b1296c1ad60e1500c6b1e03711003042ae8b45f17434874741c85f, 0x6c1ad69da647d1d3c8ed60d824b12967d9d47d1d30cc29c5a7699824b12960db06b5a769a45, 0x4fd3d47d1d398694fce78a46c1a46318a4530e2b18c6239c902346c1a65b47d1d3b4d4348c3, 0x2408d1d06c1a4dd04a2d17c5d0d21d1d07218c5d4fc902347417c5d0c82d00a2d18e5b48923, 0x904d46c1a76992347cf43c9229c5a76992c4a5b06b583854038ac63188e72408d1b06918c62, 0x6992947ced4b12960d8267d9d47d1d30cc29c5a76999d6092c4a58369d83608d26c1ad69da6, 0x8a46c1a4f0350c38a46c1a4f43c8e79c5a76999f60d824b12947d1d3d0f03b4d4349b06b5a7, 0x699834899f60d505353f4c069608c230ddd74dad68d505353f4f51d44ce739a4139ce618c62, 0x30da338e5b6c1ad69da64893f4f51318e594b1296c1ad69da667d9d60d825414d4a4c2351b0, 0x6c1ad69da64893f4f51317c5d0d27169da667d9d4b12947d1d3b4c230dad60d8247d1d3c8c2, 0x1760d775ad68c704c20d775ad68e0d775ad68ddd6b5a338cb30080fa9e97017f4a5a1500e5b, 0x6c1a64c129488d4789b06993f4891318c621760d80d604fc7018c621760d4c07080d3f18c62, 0x80d3f18e034fc693b4d46c1a6351b0698d46c1a6351b0698d46c1a648a034fc5f1764d3b4d4, 0x1a41035203789b06993f4891f3d0ed18c10352036c1a64fd221a46380d3f1a4ed351b069922, 0x6993f47cf43b4c21a4107491f3d0d4749b06992280d3f18c103506980dd26c1a64fd1f3d0ed, 0x4fd1f3d0ed30863040021a43d041d247cf435010749b06994d488d480d3f18c690f603749b0, 0xf41074dd247cf43520374dd26c1a648810836035353f3509018c691003d8360374dd26c1a6, 0x350901a41000a034fc63836034fc901a4631003d80dd3749a64fd1f3d0ed308901a41000840, 0xa64015d2981003d80dd37493f47cf43086918c3d04002040d48360374dd26c1a65353f488ed, 0x44d002408d1c1290f5df775ad68d83401d377ddd6b5a338c3274dd244c9023470398320605a, 0x48a0374dd24fd132408d18e29174340c890234701b5304a4400f43277ddd74dd26b5a360d30, 0x3083d0420360cf43b4d40f60d6c1a63d03d3b4c2040020f41080d833d0d4835d3749b06994d, 0x3520374dd26c1a64fd1344a7d6b5a3689833c8e30c9d3749b069913448e61883202a66a6802, 0x4b5a725c44d1218c620782ea6c108360360cd40f60d6c1a6534f43b4c2040020f41060cf4, 0x4a5dd74dad68d83775d36b5a360ddd6b5a3032b6a7c020f4f43b4100081002daca78017529d, 0xf5d37494d47d1d3d03d8a4701b5304b52944d12775d3749ad68d834c12944ddd74dad68d83, 0x74dd26993f44d122408d17c12174400f40ae36a03080cd3a9f60e0374dd26c1a64fd131b440, 0x7f5d37494d44e5c47d1d3f5006d1b274dd26991f3c81294ea180d4d835b060db260c1080e02, 0x48f43098360810351b46c8d4042037fdfd74dd26c1836091f351b274812b82a160db46ca03, 0x80dff7f5d374a29174400f4340c8f43c890234701b4147f2a280e024fc9017c400408d1743d, 0x1c6a580dff80a2d17c340c93d1c814542a4874741c96080d3f07841a8cc260d82040d46d1b2, 0x775d3749b26c1ad68da244890234701b49017c342345d0f5003f5d36c12d775ad07909a9801, 0xf41240010350d205256aa183040d4040d26c0d434806f96a7971134486d18c5d0f52d3f5df, 0x234701b4631885d100340c890234701b52d775b20792caa9df0335aaa4402405f0d0102345d, 0x400fd3d0f238c701b4620d1122408d18c5d0f4fd38ce2100322408d1c06d18c62174400c890, 0x2408d1743d3d090234701b5a23c9342408d17c5d1003d3d0f24c9ff061a9aae5c47d1d44d12, 0x44d12400fd3c8e3388701b463188340c9122408d1c06d18c620d0322408d1c06d18c620c834, 0x7de9700462a581001c0da562d17c5d0d0321d0725815d7f41e352ac7fc18bdeab80e5d47d1d, 0x1c06d17c32061a2a640108a984493f4f49017c342345d940e3388400f5a2400fd38ce210012, 0x688f43883274913448620c80ac069a44cf43ca034fd3d4489023463940f238ce20d03244d12, 0x18d121881e4ca9b60d82350d2049a23d0f2809d24fd3d44d129c5a3688fd38c3460d82389b2, 0xf4123d27168d83609a24000cb3a9f02b62a78011e69d00412a722c18c6244d122408d1c06d, 0x6c9d3749a247d003f4f26d1b274dd247c1296aa10480acbaa00f41240183609a20480cbce9f, 0x34d4348106c183350d2609b274a291c06d18c6d05225a89d247dd204a73a846d74913941b4, 0x448e21b45f0d05d0f51d3d03d941b06b5a33f583609a28a4701b4631b42c0901311c0a0e6b0, 0xf5003f5dd674d2880f43c913448e21b45f174400f4f43c913448e21b45f174400f4f43c913, 0x18c6244d122408d1c06d18d121882c0901311c0a0e6b00359d3521d1c06d4c12d47d1d17434, 0xd0321d0725815d0b02404c4702839ac02c0901311c0a0e6b003620400fd38ce217c5d0ca2c, 0x18c62174400c890234701b4631885d0d0322408d1c062174400c890234704b61d1d07217c5d, 0x1c12d77ddd6b58360a2c17c5d0f51f475123f4e317c5d1003d688fd38ce2100323f4e31c06d, 0x18c62174400c890234701b4631885d0d0322408d1c06d188400c8342408d18c5d0f5002408d, 0x2408d1c06d2405f0d08d1743d400fd74db44b5dd881003f4e3388400f432400fd38ce21c06d, 0x2405f0d08d1743d400fd74db060d2d775ad8b1304b513448701b463189df775d3749a368912, 0x47d1d8a4701b4632346d971134486d18c5d0f52d3f5df775d3749b06b5a3689122408d1c06d, 0x4b52977ddd6c99f674d28a45d1003d3d0f238c90234701b4630d11d1a43d8a4701b4632346d, 0x7759f674b304a4138ce20f432971134486318a291c06d17c8d174340f51d3d0690f4ed8b130, 0x80db06993f4886380d3f1a46380d3f1a53f18d3f1a53f18d3f1a4ed350c38a45d0c8704c129, 0x6751f3c0ed351e26c1a648a034fc6918e03775b06b5a667d3f3b4d41a5dd6c1ad6999f3b4d4, 0x38c631883280d3f398701a463188324fc701a4630c8620c93f1c0690c93f18c629f5d26999f, 0xc9e2775b06b5a668d304887080d60835dd6b5a34c203835dd6b5a30ca03775ad68d3f44ce6, 0x6b5a338c3d0ca7d749ad699a344ce31c0324a4e618832775b06b5a668d3048913398e31c062, 0x1c0631885d0ca0d775ad68d3f38c7018c62174321c130835dd6b5a3835dd6b5a3775ad68ddd, 0x775b06b5a668cd4775b06b62c18c62174324891d3c870581300ca0d80ddd6b5a34fd1d3c8e3, 0x836034fc6918e034fc6918d3f1a53f18d3f1a5003b4d4775b06b5a668cd4775b06b5a668cd4, 0x1a5a64a51f400ed351b069922836034fc6380d3f1a5b069929400ed351b069922836034fc63, 0x836034fc63836034fc6918d3f1a5dd6b59f3b4d430e7169da64b1225814d4fd1318e0d80d3f, 0x3506918ddd749b06999f6753f47d1d3d0ed350696c1a647cf43b4d46c1a65813f4c06978922, 0x6b5a30c9dd6b5a344ce638c701a4620c863775ad68ce638c701a432188321c06318a203c0ed, 0x836034c20d775ad68ddd6b5a34fce318c5d0f4328a4704c129775ad68ce638c620c8704c1dd, 0x474ed350c32cc026c1ad699a35414d4fd1d44cf238c631885d0c870189ad68d304887000960, 0x5414d4fd304891318d4d4fc6918d3f1a5834a5003b4d4775b06b5a668cd4775d96c1ad96d22, 0x96d1f474f03b4c33091d3c8c36b5a360d824c129401dd6b5a347d1d3ca50398d41c8706c1a6, 0x4893f1a4634fc690411f3d0ed350b38b05f1a4400f4f40f513448e618c902346918d1d3d069, 0x398e31883244ce61c06318a41398d430cc21a45f174400f42d041b06991f474f43b4d46c1a6, 0x68d30775ad68d1d3c8e30ca4139ce638c6c18832234704c129775d36b5a330cc20c9dd6b5a3, 0xc026c1a644d1217c5d0d02d05229174400f432400f21c0620c9ad68d824c11d3c870775ad, 0x8ac5f174400f4f43c8e31a67168da23c8ed941b06b5a668d00351b06b583934df374d4348b3, 0x38c400ca2b18c622408d1c0694a5006c1ad699a338c90234700c9133988d18c62880f43b4d4, 0x8742f0b414934df37410034d22cc12934ed])
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem batch_0_ok : batch_0.all checkEntry = true := rfl

private def batch_1 : List (Nat × List Nat) := [
  (92005, [0xa600d78e97011c0a5804702950400283603040028360350c320420d775cf53543340c211032, 0x34007d829d8dd20475163e4f33c88f234641744450d204588f1901c5f29b00bd2a680201f60, 0x3ccf204679a85a35da0d775cf8dc8f234701b45d11120474f2100119e6a0036d5a7c0e3429e, 0x6c9a3689763ccf21120d80e01775d77594f491220615aa8c0db56a28360350e035364d400f9, 0x3cda3689764811d3e4f33bcb10400e008ef340cd041af611763e4d06c984308440b402789d7, 0x3e4f26c9ad6111d4001c87ea800b2fa960396542280118fea480d43850d033584609a3688fd, 0x4588f1743c041dd73d20474f93bcd0335cf6bd84608f9341b2611dd73db204911aa64d400fd, 0x23c8d1905d0f0320b410008c2041cf3c8ef340cd111af611824811623c8d1905d0b4026c920, 0x101775d9605654d4811d411020615aaaa0d944f33c8ed310c2775cf4811d45904408ef3b4c4, 0x1889c2647045d0f434600bc040083218802270990c91d44c7018810008d0308a0270991c044, 0x789605781ccb2aca25dd6bdad60973308b30417330a0f73db24110280de47881d25aab8361d, 0xb829600ab6a56210cc3248920475133e4f33c86418844611605352244ca018a036c960534a0, 0xb5e275d5e50d20459133cc8f1885d11120458a023c1d5969b007e9a6806fd2980348ba5c02, 0x5a2a0033e6a7c0d58e9e01bf4a767d759cf6b5a3689775d943508f93ccf223c8d1905d11032, 0x3c85d110125a2a18dd0d2648f1c06417444108330c9131889c26470475131889c4811d3c812, 0x340cd61176474f9341a3689843cdb25d9203e5e275d8450d4223c5d1102d73da368976480f3, 0x190a053513434330c94323464188325351328062534a00493ca900cf9aa2935003e4ef310c2, 0x5ccf9308b3775ad61173400c26b5a24001d6daa800798a96214912243c325350d0cd4323462, 0x3e4ef340cd611cf6c9e273cf93418473db2789cf6c9603e58473db27881dbc6aba25dd73dad, 0xb43c0400e3bcd033584609b2835e273cf31120350d204588f1742d009204588f1743c041cf, 0xc9605352244c62534a05814d281605781d8f6ac9a14f5354350920458ed2809d23c8d1905d, 0x174440b45d1111623c6207759a6c017d69a00770a5801d6e958e08f23464174445352228044, 0xb4021103250d203e4ef340cd23c5d1102d61116111b2491e275d435088f174440b4444588f, 0x6b573308b3309006b573308b35ccc2401ad6101de06a8005cda940d06e9e8e08f2346417444, 0x6b5a35d973409003e4c22cc10309e0775ad5ccf22cd1d44cc21891d400c22816056502781dd, 0x50d204588f1742d1743c340cd611cf6c9e273cf9611cf6c9e273cf9611b273de20773caae7d, 0x2756053524282035815e50d20458f923c5d0b4100f0ef340cd611b23cc44789cf480f93cc44, 0x44d0d2d8330c862534a05814d44c62534a0789605351328062534a05801dc06ac96542490a0, 0x73db26b5733c8b301002434b60cc32188c2281605351d409003c9e0775ad5cd002cdad5cd4d, 0x5088f174440b444458a023c62174440b4444588f077d6a6c015e29a005b9a58016ba95a25dd, 0xc82d3e4d0335846c9e275dcf50d423cc8f174440b5cf481163cc44480f9341846c9e275d43, 0x5ccc22ccc2401b26b573308b3309006b41dfd2a80055aa962c4811d459133cc8f190621743c, 0x3c9e0775ad5cd4d47513308b31894d3c8c2281605351d400f25351d44c6228160565e0775ad, 0x5801ddfaab8b12047513411023e4f2188a0565e0775ad611825cd604811d400c22cca030959, 0x3cc444811623c5d0b45d0f0d03358473db2789cf3e58473db2789cf5814d3e4a0611b273de2, 0x3e4f22809d23c701885d0b4f311124489435088f1742d1743c340cd611b23cc44789cf480f9, 0xcc321894d28160535131894d2816053513188a0535600774aab25944d123cc641894d50d42, 0x78902781dd6b5732cd732d8330c8c2188f2308a05814d475133c94d47500775ad5ccb35ccb6, 0x1102d73cf3111203e4d0611b2789d750d424588f1742d00ffaa6251791e2775cf6c902835e4, 0x611cf6c9163cc44789cf50d203e48f174440b4d0611b273cf3111e273db250d20458f923c5d, 0x789cf6c920458f9110d0611cf6c9433cc8f174320b444789cf6c943480f93cc8f174440b4d0, 0x579a54d033584341cf6c9843cc44789cf6c943481163e48f174440c82d3418473db23cc44, 0x5814d4751305fb6a64d0611cf6c9e273cf93cd204594323c5d0b401bc6980340ca5c0137696, 0x73cf380d204586450c8f8b1244811d44cf93cca027584688f248a038054d50d423ccf228070, 0x189123e4d0308a01c06d310cd611b2689243ccf275dd650d424811623c6207834a6c012be9a, 0x789cf6c94d4811d44cf980dcf50cf33ca035351d44c642346202a15a72412cc0e308f244d12, 0x491223ccf280e015814d50d424912280d6053543508f280db25814d4751380dcf50cf33ca03, 0x491428b1244811d400fd3e4f33c98480e0168da25354350924488f33ca03805a25814d50d42, 0x400fd6bdad5cd724811d3bced340cd2cc067da9d3ccf934184341b2610f3789b245a0375d43, 0x334c22cc1003972611a3688ef3080cada9f0b4ef3b43c2c43c02be7a7806ed69d3e4ef3124d, 0x334ea7dcf789cf688f31b5e24811680d4380da25346d73d20474f39c5a25cd723f4ef3b4d0, 0x186af1112004af6a85cf0f1e2335cd6098473da368a3823c8d1906d53520474146d6a068da2, 0x30a685354350920475133cca02648f1b54d4763823c8d1c06d4915e53d4d1b48815c7f0f871, 0x80d4d4811d3bcc43b62c4811d44d0080d431b6035351d3f60d775cf6bdad689734811d3bced, 0x2d8429a14f535435091d44c8f234629a14f535435092047513448a02748f2347080e0150c6d, 0x2c5af6b5a35ccef3b4d0334c22cdad5ccc22ce5943d0d11124489435088f1744487cd0334b7, 0xb41075e03775d76b57350d42308b323c64174440b671689825cd723f4ef3b4d0308b30400e, 0x8b120475003f4ef3b4d0334c22cc10835dd6c9af6b5a35cd20475163bced340cd308b32345d, 0x5ccb330900775ad5ccc22ccc2401dd6b573308b35ccc2401ad5ccc22cd73309006b5732ccb6, 0x280625814d3c8a05814d47513188a0580a0565e0775ad5cd59308b3781dd6b573400c2775ad, 0x308f2281dd6b5735814d47513400c22cc32308623c8a00c9605351d44c62281605351d44cc2, 0x534f2308a0189dd6b5735814d47513400c22cca0308f230832775ad5cd4d47513400c22cc62, 0x44cf22ccc20c900189dd6b573534b3280c23c9dd6b5735814d47513400c22cca00c8c218832, 0x44d0d401dd6b5732ccb60bc0b0f2970054ba5801362950c8c2188f2308a0775ad5cd605351d, 0x580f22cca05350f5350d2da4d45d1643d0d23c8d1805d0b4040080685a981894d3c8a05814d, 0x8dd20475174589c23c1e24a9b0051ba6814e7e9901bb9a60f228160400a0534a0781dd6b573, 0x270441092047412802a0401dd6b57702c09a7c0cf269e401e0775ad5ccb300617a740768a9c, 0x1894d2724d43c441081466ea1535605350d48012b86a0835dd401cf5d9dd6b5778443219062, 0x3ccc2835dd6b5775d94d3ca11110420cc320b404008601889c11042032a8a88325356053517, 0x775cf6b5a35dd76238811684d09819ab60f835e0775ad5d9602cc321889c73daf5dd4f5351d, 0x110420c862271204750d411023bced3092041102781dd6bdad609739f5e273dcd3ce4f409e4, 0x4591323c8d17611110424811745a7d73dcd6b5a3609733bced2dc3c8dd2047504408ef3b4c2, 0x73dad5dd765ccf33c8b72d84243e11110423cd2045d162346423e7d73dad68d775d8fc3ccf2, 0x2cc2d8dd0d23c8d1805d1104243c33a25dd73dcd6cdb26bdad5dd76411023e5b383e0d781dd, 0x23c8d174440cc320b560565434348f2345d110330c82d8355950c8f17444565e0775ad5ccc2, 0x612210cc320b4444590f4348f2345d110330c82d174440b611110420cc320b4444590f434a0, 0x4588f1743c3bcd0335846c9e273db2481003e58473db2789cf3e5846c9cf789b26b57373cf9, 0x44c622814d581162808f1754d44c628b120475163e584688f323c6d481163e4f323c5d0b520, 0x5ccc22cc625cd4d400f2308a05814d475133c94d475006b5732cd732d8330c862534a05814d, 0x400c22cdad5ccc22cc8f174440b637475133cca023c8d174443c9006b5732cd4d434b60cc32, 0x781dd6b5732ccc23c94d47513188a058159781dd6b573400c22cddd6b573400c22ccc26b573, 0x5660d781dd6b5825cd4d50d0d400c22cc10308f20cc325351d44c62308a0581595351d40900, 0x17444108330b410308f33c90f4342f008320090d23464188330c8c22808d18960408f2308a0, 0x50d4223c5d1102d1111623c5d1102d111ad5cd16308b323c5d1102d8dd0d2709923c8d19060, 0x40ef340cd610446c924789d750d4223c5d1102d73cf3111cf481163cc44480f9611b2789d7, 0x73db2789cf3e5ad61271689825cd723bced340cd308b30084468d20458ed2c48f234641742d, 0x3e584775cf68da23cde273d20458f93cc8f1742d4811623c5d0f0d03358473db2789cf3e584, 0x411023bcc2409e0775ad60900341af5ccc240900781dd6b5825ccc2a25dd73db26b5765cd00, 0x6b573475003c8b3281ad5cd6053513434b60cc321894d28160535131894d281605351318a41, 0x775ad5cd00308b36b573308b323c5d1102d9351644c9c2648f234701905d3c91d400f223462, 0xb5ad5cd16308b323c5d1102d8e1605654d4751340900189e0775ad5ccc22cca058159309e0, 0x6c920475003e5e273dad611733e689775d76c9435088f1905d1102d789d750d424588f17444, 0x3ce4f3c920401ad5dd763c9a3475006b5a35dd76474f33ca4d459042709923c6d791e2775cf, 0xf27d73daf6b5825cd723bced340cd30a4d44cf33c9163cc9923c8d1c06d4811623c6d4811d, 0x3bcc426464309433c88f1b4641742d00943481162648f1743c0b41050d20474ef3b4c423c5d, 0x8e1605351d44c8d18a03535433ccf228160535434751644c8f1885d8e08f234701b54d48116, 0x775ad68d825cd4d50d20400f33c8b62cca02709904002775ad609735814d43d0d340b72d842, 0x6bdad5dd763f0f283e0d80ddd73dad68d7653d4d50d204750d400a0109773c88d1904483603, 0x775af6b5825cd00308b36b573308b39651d43cf31103350d424811623c8d1905d11289775b3, 0x8e08f23464174440b40400960535434590f4348f174440bc2d042513cced340cd308b3041e0, 0xf24430a3723c8d1c06d174444811d3ce4d3f0f93ccf2944f93cde4775cf6bdad61173480f9, 0x43d0d38cb72d8428b1204751644c8f234641885d8dc8f2346d1905d0f0394811d464ef3b4c4, 0x4214340c22ce374348f2346417444108330c9204588f2346417444940f33c9af6b5a360973, 0x8742d040021905d1102d])
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem batch_1_ok : batch_1.all checkEntry = true := rfl

private def batch_2 : List (Nat × List Nat) := [
  (105689, [0x398e317c340c8119e69900bd2a600db569701f60a5803b26955cc02835ff609732808d05002, 0xa8e0d7fe594447004679a880db56a05ce203c0ed3081004679a7802f4a9d00d24a70a023641, 0x87ea65cc07d82a5036d5a925950d3d4c12948d222808d1d07017dd35414d50d23488720717c, 0x4c01c87eaa74e0d915b46c8119e6a9036d5a9e38234741b06954129400ed341b46b5825c41c, 0x350d20d0326d1a64007078de26d1a64d1328420d7fde20721faae594c12d4a522789dd6d1b2, 0x174320d13d1d05d0c83450ca023470174340c94d50ca0234705414d4d1320615aab2503b4e3, 0x398c33085f174340b4143c0e617c3204968a6401fa698033e6a5c06fd29600965a561d1d072, 0x17c400d02d0501200c0238c321b069100ed38c6c3c0ed04968a7801fa69d00893a708d880f0, 0x596a3874721c05d0d03250d222808d1c05d0c950535434888d1c0125a2a2033e6a822b37469, 0x6daa601bf4a940cf9aa49653f4f52d4a5131c85f0b4143987217c14488e61c870541434881d, 0x4968aa40cf9aa78b46918d003b4d027872609504d129841dd6d1ad68ced38d825c4ed3401d, 0x4888d1c1e24c12d075b6aaa7d68ddd674c3400fe398d21c85f0b41477db4675003f9df6d1b2, 0x7fdb46999d50d304a48d1c1e26d132841ff7881d6daab96d226d1a6675434888d1c1b454130, 0x234704885f50d303988d1c8704881dd66a3005f5a740192a9c005f5a6001ace95965344a60d, 0x609a3608ed38da33b4d06081de06a68b05f174320b414488f03987217c2d051434c0e61c814, 0xc9821c1dd6c9a34c12238c3250c8d1b0694c1223b4d0609432346c1a5dd6c9a33b4e33b4d0, 0xb40300832608c21b069009b268d823b4e330840050020c86c1a5dd74db268d73488f03b4d0, 0x50c8d1c1226d19d50d304a48d1c122789b4675304a5b407781aaa4139ce637cdd3405f17430, 0x350d23401400da668d824c122400ed38c327759f609433b4d4234701743269922234704c122, 0x541344a47217c2d051b4675003f9b4789ff4a5ff6d19d4a5b478a107fc1da6eab940ed38cdd, 0xb4143987217c2d050e61c85f48872077d6a8c013ee9d00601a70013ee9800607a563823470, 0x5c5504a4c3051e26c19d5c4f0398c31c8147fdb05c55044d113c0e630c5f0b4143c0e61c85f, 0x6d130489e24c01dfd2aa8b0631889e5412d44d1117c3274dd2240720b46348c9e541296c19d, 0x4a4ed3408d1c05d0c98223470699227fdb4675434c12923470489ff6d19d50d304a52223470, 0x675003f9b4789ff4a5ff6d19d4a5b478a107fc1dbc6ab9f5a769923489e26d1a36755050d30, 0x400fe7fdb4541297899d30c147fd2344ce630c7217c2d051ff54129400fe3987217c2d051b4, 0x30c7217c2d050f03987217c2d050e61c86306d15a6e2c4d1324a5131c87017c2d051ff4c923, 0x17c2d6d1ff789504a5ff6d19d4a5e26c17130c147fd9d4a5133c0e61c85f0b4c3051133c0e6, 0x6d19d5412930c147fde26d19d541133c0e61c85f0b52930c147fde26d19d5412944cf039872, 0x7fd237fdb45412930c14789b4675293c0e630c7217c2d051ff48ce61c9ff6d1504a5237fde2, 0x789b4675504a4f03987217c2d7fd237fdb45412948cc3051ff789b4675504a4f03987217c2d, 0x4a5b4674c33c0e630c7217cf03987217c2d006f1a580161a957fd237fdb45412948cc3051ff, 0x775b268d825c4ed38cc3775b268ced38cc368ced38cc33b4e330ced38c0cace977fd237fd50, 0x541134445f30de23c0e61c8a07fd5044d112345f1767d6b5a3685735c4fe3b4e3340c360d82, 0x53513444f03985f04af6a64011fa980334da5ca07fd5044d1130c5f7899d3c0e61c8a07fdb4, 0x50d13505112408d1740ab6e9a0519d5ccf030c146d19d399b47f5d37497330ca0278147fd50, 0x3999d281b46c97330c900d014279ff7f5d37495044cf03986e7f54d4462c18c624889e5414d, 0x38cc36b59d3b4e35cd826d1b274dd25cd7144d113c0c317c340c8e6188186e69b5ccc3050f0, 0x6252a6ca0940ed340ce609df775b46c9ad68da15cd713b4e330d73609b46c9ad68d735c4ed, 0xc6af050071669f74ddd6c1ad5cd71904e330c400f4e23c0ed051a5a78011fa9d00439a7090, 0x68da15cd713b4e330ddf7759d3b4e36c1735c4f030ced941b46c9ad68da138c8c1307b1b866, 0x50ca05062c18c6248943504a02788d910c3608fe6d1b268da160d82400fe77ddd74db46c9ad, 0x5353d44d112808d1b85f176385414d44d111b8632809e5413d44d112808d8b05f0d0321b922, 0x2345f1742d0527d68da137cdd965435051344490234701b85f0d0a0279504f5112345d8e150, 0xd14d50d414f51128090234701742d2809e541134445f0d0144f4f0398720d0902795044d11, 0xc982699221c13048943874620d03250d412809e2408d1c06e5414d48d2244d11234631885d, 0x3408d1c05d0c9823b4d0775a3608ed38da668d223b4e33408d1c05d0c98268d303b4d01c05d, 0x775b268d4338c8d1c05d0c982775b268d30488ed38cd02347017432609dd6c9a350d303b4e3, 0x38cd02347050c8d174324888d1c05d0c982775b268d434c0ed38c8d1c0ed341824888d17432, 0xc982835dd6c9a34c1223b4e33408d1c1432345d0c922234701743260a0d775b268d30488ed, 0x1c870609a7699224fd3d44c5f1742d019e5a58014129500c8d1743268d223b4e33408d1c05d, 0x6092223470835dd6c9a34c0d060a0d775b268ce33761d0b414048f0398c33c0e617cf0398d0, 0x4888d1c05d609434888d1c20d775b268d3034182835dd6c9a338c0b0569701bb3a588d17432, 0xc8d174322340733e9a4893048943234742364139ce61b05f0513ba64012f6982347017530, 0x581a712250e110c814048f03986318890077d4a6cd060a0d775b268d3038d2250d3d37402, 0x60a0d775b268ced3c012bc29e844321b06937cdd00c020c86c1a4143c0ed04a04a78011fa9d, 0x60a0d775b268ce78ac5f174300b414048023c0ed37c1402a7da7d2260930835dd6c9a33b4e3, 0x68e2b3745f1742d37c300501200ce617c5d0d0320b4021b014032aca8182835dd6c9a348930, 0xbeea14c002488324fd3d2346c1a41403314a81828420d775b2609a34c1733b4c360a0d775b2, 0x1c80ca9ea49653f078dca8d3d54012b72a2835ff8b45f174340c8741c950534127f2a24b014, 0x74da76986b1e03711003042ae60a10835ff77ddd69da648d22904e7398741c85f174340c874, 0x4fd3d4d06c1a610835df775b46c99d3b4c268cc3874741c9505353448e5b4ca10835ff7f5dd, 0x5414d4d1294f5504f5344ca10835df775b4675504d210835df775b4675348420d77ddd6d19d, 0x541298420d775b46760d775b4676594b12948d225414d4d12c4a5238420d77ddd6d1b267d9d, 0x54129835dd6d19d4a60d775b46760d775b46760d775b4674c396d23489a75414d4d12948dff, 0x699234894d50c8d9752948e10835ff7f5dd6d1a76999d5414d4f5344a5238420d7fddd6d19d, 0x8420d7fdfd78de277ddd74db469da65414d4d12948d22835ff789d3535344a610835ff775a7, 0x8c3050f0398df050c34c0f039ce63407260a0d775a7699227fd3f4f5139f5a76992254134, 0x17c5d0b40268cdf3745d00e5d4a610835df775b467d9d30cc2835dd68d9f3c0e7398df374c2, 0x68d3f4f5133c0ed39ce637cd01d0721c06917d82488c3835ff775b268d824fd3d44ce638c72, 0x398d01d0721c18269da64893f4f51317c5d915a64b1234899f4fd3d30cc21b069835ff775b2, 0x6d1b267d9d308d477ddd6d1b267d9d348d030982775b26097330da337e2d1a45f0c8f03b4e7, 0x3b4d07fd824a5b468d9d4a4ed38db468d9d3b4d08b45f1742d052456d1b267d9d350d277ddd, 0x2346c1a610775b268ced38cd023469609dd6c9a33b4e33418268ced38cd0609a3608ed38da3, 0x4c0ed38c8d1b0693b4d060932841dd6c9a33b4e32345d0c88d1c1304883250c8d1c13060932, 0x2345d0c9a769922234706993048943234704c12250c8d965344a5238420d775b268d5053543, 0x48d22535434c123489dd68ced38c8d174323b4d0234706093038c70775a7699223b4d060943, 0x3987217c2d051a33b4e638c7217c2d051a33b4e638c7217c2d96d328420d7fddd74da76992c, 0x541297fd9d4a5b06757130c147fdb4675293c0e61c9ff44cc317c2d050f03987217c2d05182, 0x3987217c2d0524138ce230c400f4323c0e61c85f1742d30c145412944cf03987217c2d6d1e2, 0xd02d541296d19d6c17130c14788f0398727fd5044d11398c317c2d051133c0e61c85f0b414, 0x3b4e3341ff609296d1a3674ed38cd03b6385414d44d111b8632809e5413d44d112347217c5d, 0x234704c12250c8d8b46917c3d54134400ed350698420d7fddd6c9a34a4ed38de2775b468d9d, 0x2808d1c14d4c1dd68ced38ced38cdd34003609432345d0c9dd69da660922234706993048943, 0xb4143987217c2d051a33b4e638c7217c2d9652c4a523489a75354348c8d1c08d1743269d22, 0x17c2d050e61c85f0b41400e200c82d050f0398e21c81454129401b4675b4789ff44d1130c5f, 0x5352948e0d7fddf775b4541299f5d26b5a36757144d1137cdd30c5f174300b414444f039872, 0x5414d4a5ff74dd26c1a648e0d7fd505352977ddd765b06b583965304a5d3749b46992378950, 0x6c9a33b4c3965304a522775d369da653530489dd74da76993048d229712374dd25352d48de2, 0x835ff77ddd6d19d5412930ddd6d1a3675293b4e36d19d3c0ed30e456c9a3608ed350d277ddd, 0x1742d9f5d269da64c123489dd69da653543488a02347074da65353048d2250c8d9752948e10, 0x5413d44d11234891c85f174349c5a360d825cd7130cc26c9a3608ed38cc368ced398e31c85f, 0x77da360900348c3309df775b268cdf374b304a1d1c8701b85f0d032281504f5134447217c34, 0x4f5134446e17c5d0d02d0513d3c0e61c85f1742d052456d1b2674c277d9f3c0d4775b2308d0, 0x77ddd6d19d3c0ed30e7d68da1675735c4ed30cc29652c4a52348a5b6c1ad60e7d69d299653f, 0x174349653f4f513444721c05f174340c82d96d234894d50ca02367d68d9d4a4fe3b4e334840, 0x8b05f174340b4149f5a3684df37412874701b85f])
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem batch_2_ok : batch_2.all checkEntry = true := rfl

private def batch_3 : List (Nat × List Nat) := [
  (92509, [0x88d1805d0c80202348a600cbb29702154a5806dde95775cf38c8d80ddd3c8e33409c23402, 0x38cf280d4f5352244e03835dd73ce33ca0353d4d4891380e0d775cf38cf280d4f5352244c04, 0x53d4d4891338cd0308f280d4f5352244e03835dd73ce3340c23ca0353d4d4891380e0d775cf, 0x5ccd02d8b30420d775af6b5825ccd02d810340b6340b6835dd73ce3340c280cf283603775cf, 0x2d8b31c0f2835dd73d003c8e32360353d133c89c5352448a03581020420d80de0775af6b582, 0x38cb3040022d8320088d1805d10100408f283603781dd73daf6b5825cd60535224090038cd0, 0x80dcf5814d491224090038c9c234601744040a0d80de0775cf6bdad609735814f5352444d02, 0x68d825ccd02cc8d1c010008b62708d0c81000a0353d4d4912244cd02d89c23460174400c802, 0x2cc8d040022d89c1c03200a0353d4d4912244c8d1744080dcf5810038c1040a0d781dd6bdad, 0x40022d8320084083603775cf5814f535134090038cd02345d10102835e0775af6b5825cd02, 0xcc144be992360353d4d489134089c10070835e0775cf6bdad60973535244890038cb32345d, 0x789dd73dcd6c9ad68d775d902400f938c400e50283e0d781dd6b5a360973408b72d83273ce3, 0x5ccd000577a740722e9c8dc8f07854a6c018b69a80d4f44c705352280d4f44c702348f945e4, 0x88a9e008320094d49122100320400280dcf6bd7358102400e33404040810835e0775af6b582, 0x40020c8021010040a0d781dd6bdad60973965174349c1103353d4d4910f434600e4330e40c, 0x38c400c80253524489021001083603781dd6bdad60973581003414d4920d80ddd73d60408e3, 0x180400495ea814d49203580400420d775cf38c020c8021010002c66a7c10033bda780273d02, 0xa820353d135352448a035820d775cf8dd20475163b4b62708d310f248117458b72d88f17432, 0x18860110422700c902a280d4f535130531fa84020c80223c6017440040020c8021804004a93, 0x965174349c2648f1805d110424912253c1e142a32700cf3ea280d4f5362917432270604348d, 0x3e4601743c0e4b6340180f6a6004b0a9603965174349c2648f1805d1104253524488128e6a4, 0xe433491224810f434f938cb61805d0e43353d4d43d0d3e4e32d860174390ccb61805d0e433, 0x6170aaa035820d90504409e0775cf05161aa667781dd6b58207819aa2035820d775ad6be21, 0x48117458c22d88f234601743c0e4c44110275dd62345d0c89c4915c564c430860101cd41102, 0xffaac80d6087c32310c21805d10104409e47881e1feab40818b4aaa80e0d874440f0390cc32, 0x1ccea60102d80ae5697040015ca958743c0e4c4308b61805d108404912241102791e25801d, 0x1bdca724d45d162708f078d1a6c0140e9a23e1d0f0390c8b72d8600cc1464e990406017402, 0x45d1627120474ed23c6017432100126aea002c0fa7e1d0f0390c8b61803c03288a78012fa9d, 0x2346017444108330c916434641886027044032a3a8814b96a104a76a824d45d16270994811d, 0x2d8601743c3e4d006070a9801216a55827d75dd653d240788fa8c0ce12a23ca374349c2648f, 0x3c89c23c8d1805d0f0390cc32475172d89c23c601743c0e4330c9202d8601743c0e4322711d, 0x609b36c904781cf40814656a999de0775ad07866aa1ad934fc3e4f33c89c265764811d45d16, 0x528a564141102791e2735027901e14aac945e4789cd40a0f7901e2caab062a6aaa513e584, 0x6127d789b2238811684d09819ab4049650f434440b42f0088e2045a13426066ad005e4a5810, 0x5dd763c9773cd7753d4d4891d3cd4f534f29f5cf735b36c9af6b5773f0f93cddd73cf96bdad, 0x3c9d673daf6b573458ed38cb72d88d0c8b70cc641889c53d4d4911727267781dd73dcd6bdad, 0x75dd66c9826cd02781dd75dd66c9826cd02781dd75dd66c9af60902781dd75db260902775cf, 0x40a41411023bced310c26cd8441102781dd75dd66c9826cd02781dd75dd66c9826cd02781dd, 0x734f3a25dd73db36c9af6b5775d90283e0d791e2775cf735b36c8f983e0d735af5d9cf6b577, 0x2da4d45d1638c8f2345d0ce4d45d16270994811d264f33c91745a8973dcd3bced2dc3ca25cf, 0x2349c80d4f5350f4346017433a25dd75dcf7354f5352443d0d3b43973daf6b57343d0238cb7, 0x6b5849f5e26cdb2238811684d09819ab4049a14f5352445d0d2709923c8d1805d1104249122, 0x4811d4110223c8d19060174402720f835e4789dd6c9764811d3f20f835cf734f9835e0775af, 0x83e0d73dcd68e1f0cc3219062270994909c9651d8dd204109c791e2775cf6cdb26bdad5dd76, 0x180321020f835cd411cf945e4789dd73dcd6cdb26b5775d90283e0d791e2775cf735b25d8f9, 0x735043b4c21803210104409e0775ad609af5ce29174402712047504409e4789dd6cdb24911d, 0x73dcd53d4d45d043b4c223c60174400c9cf735043b4c21805d1003273dcd410ed30860101cf, 0x45d168743c0e4330c8b71803c0e6374811d45d16271244811d45d16410ed3088f1805d10032, 0x1743983603775af6b5825ccd02da0d775cf38cd02da1d0f0390c8339f5cf6b5a35dd763ccf2, 0x434f22708d1c16053d4d491224349c83603775cf6bdad609735814f53524434e3340b623460, 0x80ddd73d4f53524434e30ce513843c0cde0775cf6bdad609733c8e32dcb61c06e1884249122, 0x4360d80ddd73d4f53524434e30bc2d01214340cd308b72d8b32c4330b4029a14f535244360d, 0x9a14f53524])
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem batch_3_ok : batch_3.all checkEntry = true := rfl

private def batch_4 : List (Nat × List Nat) := [
  (95613, [0x74d2280d4105002835d35352943ce20cc3200a037754343d00300bd2e48f23489190620d802, 0x4a50f835e274d2280e0d80de274d4d4a50f835e274d4d4a52243e038360374d2274d2943e0d, 0x789d3535294890f835e274d2280dd35352943e0d80de274d4d4a52243e0d80de274d2274d4d, 0xe9a9680e0d80de274d4d4a50f835e274d2280dd35352943e0d789d348a0374d4d4a50f83603, 0x4a4e24020d80de26d1b277e0d789df78a0380943504e3388df23c8d1805d0c80202824a6004, 0x941b0699a360d8245d003f9b069929489174a5176d1b260d824a51738900789df6d1b260d82, 0x43ce260d82400e26c1a660d4d4a5008360374db06994d4a52243e0d789d3489d35352943ce2, 0x5352945d008360374db06994d50d2943cc02f48f234601743d3898360900789d36c1a653529, 0x51824020d80dd3749b069983535434a52245d003008f18182388bd2345d0f41474da660d82, 0x23c8d1805d0f414609008360374dd26c1a660d4d50d294891743cc023c600cce22f48d1743d, 0x300bd23c8d1805d0f41460d824020d74db06994d4a5227883380e0274dd260d4345ce2300bd, 0x1805d0f43305100388bd2345d0f414835d3749b060d17401820ce0374dd26994d50d2945ce2, 0x50d17388bd23c8d1805d0f43305183609008360374dd26c1a6535434a52245ce2300bd23c8d, 0x3008f190bd23635270994c12945ddd74dad64d8360929775ad64c330c8124d2990ce0374dd2, 0x400e20f43383603789b0698e20f5d345e0d4a414789836090080e0274dd26c1a650d4145d16, 0x458c02f4939711774dd24b5174588f188183d29b0045fa681460d824001480db06998360929, 0x4a4e20f414402036c1a6389d345c33835293883d789836081440203809d3749b06994350517, 0x190df05002388330c802608e218832699162486202ad3a701474d8360917400336c1a660d82, 0x4c12d4a517459df775d36b59360d304a43d6090077ddd74dd26c1ad6999360d174590023c8d, 0xf41474dd260d8245d000cdb0699293883d051000520374dd26c18350d17401826994145a37, 0x458df24c1401002388330c8040458360900189d3749b069917458c02481e28a9d80c33834e2, 0x4976a84330f4330f41402cdfa800145e9f0046ba7a506d100749a6459d3749b0699304b517, 0x69983609d3749b069812a06a160d826c1a674dd245e1d0b4040085d1102d01011401b069930, 0x401b46c9d3748380c01f05c0a116b004583609006c1a64589905191a8983609b069983609b0, 0x74db060d1745900388df0cc1401182009b20c9e218a03809432781e126a30cc3d0501160d82, 0x6c9d374917458e237c3305004008321894127814656a40e03007c1702845ac0114001401011, 0x74d304b5dd6b41e3b2a60049ea9603836030e03007c1702845ac01140014010116c18340182, 0x5c0a116b00450005004045b040007052a78dc9324930458c02f49c265d374930458c02f499, 0x4005d1404d051b46c900749b46c916264140101174dd24c1164009974db44c12d774380c01f, 0x749b46c916264140101174dd24c1164009974db060d304b5dd6b4380c01f05c0a116b004402, 0x4589245d16300bd2709924cc02f517264380c01f05c0a116b0044024005d1404d051b46c900, 0x4590d3888f234601743d74dd243d0d0cd0037c8d1743d052374c12977ddd68da18d49c26493, 0xc8040458360900189d3749b069917458bd24a7168d826c983609df775d3749b26b5a668d17, 0x4a5df775ad64c330c88d18832941b4401d26991674dd26c1a64c12d45d1624cdf0100238833, 0x775d368da160d82535293f8df0520d775a3684fe37c1400a374c12d4a51777ddd6b59360d82, 0x96da145d003f9b0699294891760d825814d4c12983603])
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem batch_4_ok : batch_4.all checkEntry = true := rfl

private def batch_5 : List (Nat × List Nat) := [
  (91497, [0x836035360d80d4783603534020d03200a0d80ddd74d4744cfc2fcbd2e4902348918c620d802, 0x51e0d80d4d51e0d80d4d8360351e0d80d4d51e0d80d4d80d47836035360d80d478360353547, 0x3f0e617c3204679a6401bde9802154a5803ef69548a0d80d47836035360351e0d80d4d83603, 0x75cfc3ca0d80ddd74da75e9475193d44d122fcbd2e49023463854fc3c8e637c030097a44d12, 0x50fc6bd8474db283603789dd74d7a53525009a744c145e9253f1846c9d7835e2775b200814, 0x2f4902345f174340b402050fc6bd8480db251c1483603789dd74db25e94d51d2544cfc39802, 0x2fcbd2408d17c5d0d02d008143f1af611b20520d80de2775d35e94d51d4649513448fc398bf, 0xd02d00814608fc6c9af61203789d36c94744c1483603789dd74d7a535474fd2544d123f0e6, 0x609d36c81480de274d4744cfc0520d80ddd74daf6114d51d2544d123f0e62fcbd2408d17c5d, 0x80de274d4744c1483603775d35354749513448fc398bf2f4902345f174340b402050fc6bd84, 0x51d130520d80de2775d35354749513448fc398bf2f4902345f174340b402050fc6bd84609b2, 0x611b2835e269c143f0f280dd35e9474f51344a29174340c80aa8a9a050fc6bd8460a0374db2, 0x6c9a761113835e2775b25e92574da744e0d80ddd74d474f5252fcbd2408d174340b402050fc, 0xd02d008143f0143d014008f9610fc3c8340c9a76997a44d121881848a9b050fc051843f1d3, 0x374146bdad69da66097a5dd2c44d123f0f237c143f014610fc3c9a76997a4b12544d1217c5d, 0x80ddd74d7a4fd25050fc611b2835e275e0351d462fcbd252153f0f93c8df611824b129474f2, 0x4fd3d44c5d0d02d0091d050f48b12c4a5136bdad5dd76474fc3e4df0500688a9f00455a720d, 0x44dd3474dd0500af26a080d3f4f45d0d02d0081401bbda7d8474db2835e2775b25ea0374da7, 0x3f0f93c8df050125d98469da65e91f3c80caeea16120d80ddd6c97a4fd3d174340b40274da7, 0xceea178a0d80d4780d4d74de283603745474fc6d60a0374da76994d44e71699775d92947d1d, 0x78a0351e674fc7206098a8c143f1d369d8460a0d745a68a4701b4631b4147a2a269d826980c, 0x3e5840d032609a76991344862248340c93f330c91c0340c8725193d05198a9018862a374e0d, 0x1d07217c5d1003d6bdad609775d91d3f0f93c8e3389af609775d8fc3e4e3388fc3e4f43c8e3, 0x1b52c4a5ad699820791eaa1af01c13a9c14048fc3e414a52a60046aa960d759d780e5b44d12, 0x8b0631b52c4a4891607b12872186af835d7854fc3e4f237c14048f24c12e74c127bea98b063, 0x51e2c17c341743d4b12947d1d3d05d0d03d3e5ad69d84609774a4f46b4f98b0631b52c4a5ad, 0x44d121c06d18c6d4a5af6b5a7699775d91f474f28a4701b4631b4891607b12872186af80e01, 0x50023e5843f0f20d032009a76997a44d12398620c97a4489218a2c17c5d1003d3d06d4765b, 0x4c11d3f0f237cdd854fc3c8df00c0244d1217c5d0c802854f43c8df3745f1742d00814474f4, 0x93cf237c1400e2c]),
  (97651, [0x7759f674d22cc30040c2400f22ce0d7fdd348d22309ff7753f4f5133c8d42cc90234741c870, 0x1c87074d83609735414d4c930400e600a10835df775d367d9d60973400d22cc300b41000a0d, 0x74d836092239890234741c802835dd67d9d5414d4c0d22cc30040e64890039ce638c9023474, 0x38c901d002835dd74d9f675504c0e638cd22cc300b4104f522400e623462398901d1504c100, 0x3429b2408d01c85a69003990039ce6052a4a64014269838c300b40728e96004a2a558360900, 0x3b4e73b4e73b4e73b41258e9e60d9f2cc011b29d004cda722b3c0ed39ce6188e73989018c1e, 0x6093247d1d3b4e71b1e28420d7fdfd775d36b5a360d8247d1d3b4e71b210835dd6b5a33b4e7, 0x3993d4890074d504c18360a10835dd67d9d1ac780dc4400c10aba10835ff7f5dd74dad68d83, 0x54130052a2a840cf8aa08ac6239ce637cdd2408d1b06918814048e61b00cacea04000b04e9f, 0x4b1b06b41e236a600479a949023474033afa92594fd231d01e3f6a31d15053412d96a24f5d3, 0x1d1a76999d5414d4b129489003c8ed3492c35018462a874e0d7767167cd402acba9e5b48950, 0x3b4e73b4d4348901d1b25412c400ed348d477db405187aa582835df7764139ce6350d218890, 0xa640123a95a25ff078f6aac6b1e03711003042ae8401e2deaa835e38a46c1a55047d1d3d0f2, 0xa78010de9d00470a724139ce6308c33c0ed39ce61889018c1e42a9b2408d01c0aa68e60526c, 0x39c902346c3c0ed39890234c339c6c3c0ed398e73c0ed398e73c0ed398e73c0ed39ced049e3, 0x18e2b3c0ed39ce63c0ed3506b1e03711003042ae841dd675dd60d8267e4139ce630cc21b062, 0x374b300e594b129489234fd3d1d0638acf03b4e7398724fce7904e7398c230cf03b4e739862, 0x74e5b6c1ad69da64892396d225412c6c1ad60c6b1e03711003042ae841ff7759f47cf4348df, 0x915b46c99f674d2351b46c9e27fdfd74d231ac780dc4400c10aba10835dd6c1ad69da67fdfd, 0x1b0f03b4e63c0d49f5e27fdfd74da347d1d39e897fdfd78ddf775ad6091d60dff74da347ced, 0xc028b463915b06999f48d2230d3f4f4e739a2b3c0ed39ce6188e7398638a46c1a46239c90, 0x1e03711003042ae8420d77ddd67d9d348b31ac780dc4400c10aba10835df7759f674d22cc2d, 0x6b1e03711003042ae8420d77ddd67d9d37cdd348b300c6b])
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem batch_5_ok : batch_5.all checkEntry = true := rfl

private def batch_6 : List (Nat × List Nat) := [
  (92514, [0x835e0775cf6bdad6097338cd0308f2340c21906280ddd53d4d50d17459133c8d02dc9c26470, 0x80dd358130411022d83c0e4100100283603781dd73dcd6bdad609734090038cd02d83c0e410, 0x80de0775cf735af6b5825cd604090038cd0835cf7348d010642706453524408e3270991c002, 0x38cf2835dd535163c88d1909c4920373d60400e3190f2270990100253524489022d83c0e60d, 0xa6c0143e9a008071e298835dd73ce387c2f02aafa5c0140e96004a2a54644009c49203581cf, 0x3b4126dea0492035820d775cf400e302bfaa7c0cfb29e0046ca748d190070ae9c8dc8f078de, 0x775d753d24078aba8c0ceeaa2480f2052a1a8412aeaa05352480d60835dd73e374811d3ccf2, 0x6b64d3f0f93ccf22346427120474fc3e418366a6835dd6bdad5cc011b2a599de4775d783603, 0xaa20d775cd782374811d45cf93cc9c26520474f93cd823f0f96bd8402a8fa9e035820d775af, 0x6263aa96083e0d944ef3b4b60f0c4411020618baaa038367d73c146e6a999de0775ad0788e, 0xbc0402ae4a5c0130e9600479a5651791e2735027901e1daac945e4789cd40a0f7901e33aab, 0x5288a640201c38a62374811d45d043ccf23b49c2660f835cf7354f4811d410ef3b4b72d83c, 0x23464271cf7352047504408ef3b4e32d8b78dd2047516234f345c8f1908e2045a13426066ad, 0x2dc2f01241411023bced23464271cf7352047504408ef3b4e32d82d008b70be41411023bced, 0x3ca4d3f0f961289775b36ca0f83641411023bced23464271cf7352047504408ef3b4e32d82d, 0x775cf735b36c9af6b5a35dd76411023e60f835cf7365945e67781dd73daf6b5775d94f534f3, 0x409e0775af6b5825ccb78dd2047504408ed73cef41102781dd6bdad60973a25cf735023ce89, 0x488f280d604020d775cf3ccf283603775d353d4d45d16944f33c8ed73dcd4811d410ef3b504, 0x9f5ad5dd763f0f93ccf2411e4789dd73d76410f96bd846ca0d791e2775cf68d763e4f33c924, 0xa513b4c4309cf3bd04409e0775cf735af6b5825cd0238cb72da4d3f0f93c8f345d1623c8d, 0x5cd0238cb72d82f0b404944ed310c273cef41102781dd73dcd6bdad60973408e32dcb60bc2d, 0x944ef3b504409e0775cf735af6b582]),
  (92325, [0x775d3310c2190620420d80ddd6bdad68d775d97353d4d50d17459133f0f93409c264700c810, 0x6b5775d94d491223bcc22cca0100320400280dd3580400c81000a0d80ddd74c400c81083603, 0x1889c2652400a035806410032835dd74daf6b5775d8ef3b4c22cc9c234641881000a0d775af, 0xc81000a0d80ddd74d60100020c802835dd74dad5d94d458ed308406bd773bcb3040020c864, 0x6b5775d9603bced308b310010835dd6b5763b4c2008321906227099009af5dd4d491223bcb3, 0x775af6b5775d8ef3b4c22cc10005fca54020c8641889c26402535244883200a0d80ddd74daf, 0xc814b7a99835dd6bdad5dd763bced308b30400201c4ca621d0b40201aa6a604002c6ea5e0d, 0x3100aab69f0046ea74020c86201c85a723723c1e3769b00510a6a0d775af6b5773bcb304002, 0x5352448a0d80ddd74d60835e0775af6b5775da4d45d16271244811d3b4c231012576a093cef, 0x75dd6781dd75dd653c1e37ea32cc1000832190622700cfdaa2835dd74c14a8ea14920374d60, 0x775af6b6374811d3e4fc06113a980114aa504b98a927d75dd66c95c565b3781dd75dd6781dd, 0x3c917270994811d45917270994811d4588d1909c609203e4fc6bd8402abfa9e0d80ddd74e0d, 0xaa667781dd75dd6571e0775cd6b5823e4fc78184078b9aa20d80ddd74e0d781dd934fc3e4f3, 0x4588f234601743c0e4330c83c0e4330c86418839310c22703248102100c4411e0775cf0519a, 0x781d6781d6781d680e715dcfc238811684d09819ab60d8dc8f234601743c0e4330c92047517, 0x96517934fc3e4f25dcf3238811684d09819ab60d775cf835e0775d673e0d781dd759cf781d6, 0x99de0775af6b5775d8fc3ccf2775d353d4d45d168743c0e4330c8601743c0e4330c83c0e4c4, 0x43d0d2d842781dd6bdad5dd763e4e30e6413f0f33c9dd74d4f535174588f2346487c330c862, 0x434ef3b4b72d844109e0775d674d4f535244891743d0d2dcb6234421909c73dcd53d4d49122, 0x25943d0d0b42f8843399dcd6bdad5dd7653d4d4910f])
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem batch_6_ok : batch_6.all checkEntry = true := rfl

private def batch_7 : List (Nat × List Nat) := [
  (87671, [0x174320c00300a0775da35f56f5b543458df300bd2e48f234641743275d7d5bcf237c701885d, 0x424f237cdd0c00300a0d81e06775d768d6f5b54d50d4249116424f237cdd300bd2e48f23464, 0x234641743281dd7835e2775d781da3688f33ca0d80e01775d7759b268d4f53549491224811d, 0x68943480f237cdd0c003009e283607819dd75dd668da25bd6d5494d50d204590937cc02f48f, 0x5f55253524425a3688df81dd768da250cf2835e27757d53524489204590968da237e0775da3, 0x5088f23464174300b40202a79a580140e9568da237da3688f281dd77594349122835dd75dd6, 0x75dd650dd7759a36897d53d4d4811d37cdd940f33c9a36892243d0d3ccf26c924489d775943, 0x1e69875dd650da36897d53520474df374030c0071e29781da23ca0d81dd748a0d775d775952, 0x50d42300bd23c8d1922c491224811d44cdf1c0f24494f53520474df374030083204962a6401, 0xc9435091623c6206117a6c011469a81dd7835dd68da237da3688f33c92448a0775dd65bd6d, 0x68da237da3688f33c92448a07819d77596f5b543508c02f49385403008f21104200924488f2, 0x68920474df374030083268da2480df19062688f248943508932488d1880ab7a9c75e07835dd, 0x805d7759a36896f50d2037da23c9227596d50a503ccf268da248113448f33c92047513449a3, 0xc869f0045ba7a594750f400fd37c320b414049a23c922189422481e2f29d75e037760781a03, 0x4811d3ce5943d0d1104253d4d4912243d0d0c02d0501253d4d4811d400fd0501268da237c06, 0x4750f400fd37c320b414049a23c92218942248390c02014c1202ab080e0175dd668da253d4d, 0x448f33c94f535244891d44d1268da253d4d4811d37cdd00c02688f2489435088f0c88d18a59, 0x3748f234641742d00c02935003f4f33c8701b5a36892447513448f33c9a36894f5352447513, 0x3ccf268da24890f434f33c9b24912275dd650d4223c8d1905d885244894f5354350920474df, 0x259509204750937cdd23c8d1905d0c02d00e50]),
  (92502, [0x340b623470176442dcb60f0390bc0402348a5c02f4a9600bd2a54d030a03774f2340b72705d, 0x535134110238cb6234601743c0e410835e0775af6b5825ccd02d88d1c05d0f1dd6bdad60973, 0x38cd02360353d4d489132708d53524488a08360373dcd5810238e0d73dcd408e30100280d4f, 0x38c8d270990100253524489022d88f234601743c0e60d80de0775cf6bdad609735814f44d00, 0x73daf6b5825cd60535224090038cd080d4f44c8d2714d4912283603775cf5814f5351340900, 0x5352244c8d1805d0b404008071e2982349c0100280d4d49122408b6234601743c0e60d781dd, 0x408b72d83c0c9cf6bd7338cb70cc6005145a649c535244896083603775cf53d13408e380d4f, 0x1c7da723723c1e19a9b00590a694d48a0353d132348f944ef3b504409e0775cd6bdad60973, 0x8dd20475174588f1805d0b404008ed1001256ea0835dd73d0038c0b2029f033eca78011b29d, 0x10022dc4410916234642700c79ea280d4f535130531ca8412a3ea05352480d60835dd73dcd, 0xb42f010021104249122049a8a927d75dd653c1e09aa32700cecea280d4f536111083c0bc2d, 0x58eaa80d608367d73d0205177aa64141102341e0775ad611820784daa1af5cc0128aa580e21, 0x775af6b584238811684d09819ab60f8366753d4d45c8f1805d0f03973dcd3bcc45710440818, 0x40a1d0f0390c8b70cc641889c265242724f3ccf24894f8a45d0f0392712047504408f9341e0, 0x3bdcf73504408ed73cef41102781dd6bdad60973a25cd73c8e2045a13426066ad83e0d73dcd, 0x4588e2045a13426066ad83e0d73dcd410ef3b50440a0d781dd6bdad609732de513b4c4309cf, 0x408e32dcb60e64d3f0f93c8f35cd174591338cb723c8d174339f5ad68d775d8fc3c9cf3cd17, 0x910b72d82f0b404910b72d82f0b402944ed310c273cef41102781dd73dcd6bdad60973])
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem batch_7_ok : batch_7.all checkEntry = true := rfl

private def batch_8 : List (Nat × List Nat) := [
  (97525, [0x5353048d223b4e3100320520d7fddd67d9d5cd3f4f5133c0ed350d234090234741c8700c814, 0x1c80274d8360950535303b4e310032835dd67d9d488c330890234741c802835ff74d8360950, 0x67d9d488c330890234741c9d35414d4c0ed38c400098360832835dd67d9d488c33089023474, 0x38c400098360832835dd67d9d488c330890234741c9d35414d4c0ed38c400098360832835dd, 0x1c80274d50535303b4e31003200a0d7759d6093d488ed3088d1883260d9f30c901d1d354130, 0xa620d7759d608ed3098367cc338c4002c6ea5c0139295009830ca0d7759f6752230cc224074, 0x4893f4f49018c1e3429b60d82835dd67d9d30cc23b4e300c902343201c85a6814a96990050b, 0x1b0400b4143c0ed0495ba78011be9d004cda725b674c3309b0698f039ce6189e2835ff74d23, 0x37cc3175234fc5f0c02d050123c01402aaca7dd35413d4c12274d504c18360a0d7759f6761d, 0x18c62174321b0400b414031e9a80e396db06b5a76999f60d825412c48d2230cc267d9d4fd3d, 0x9653f48c74078fda8c321d15053412d9aa274d5053530052a2a858360a10835dd67d9d30e2b, 0xb26a78a45d0d032240741002d051504b0f0351b06b41e226a60047ba9490234321d00cec2a4, 0x519caa58277e0d77629174340c8901b0ed308400b4143c0d406114aa1d3835dd9c59f3500a, 0x6c1ad60c6b1e03711003042ae8420d78e2b18c622408d1b0693c0ed350d26c8c23c0d477db4, 0x60929309833c0d46c1ad69da696db06b5a76992248e29174340c8901d0400b4145412c3c0d4, 0x7fdd348d224fd3d18e4530e456d1b267d9d308f0351b46c9e27fdfd74d2396db06b5a76999f, 0x4fce317c2d8b46396d9d350d26c1a7699234893f4f67d67d9d30cc26c1a63c0e73986278a0d, 0x8b45f174300b414048038b45f1743496d328420d7fddd74d9f6752330cc2]),
  (91942, [0xc80683603775cf51cf33c8bd2347018a0d80ddd73d4d5254751920468bf2f494234701885d, 0x384600cc320180400a0d80e01789dd75dcf68d4f53547519204690d38cbf2f4942346218033, 0x435cf68d845d8e373db2611763c80400a0d80de2775cf6c9a36897653d4948920434f33c8e3, 0x775d773daf6118253547519204690d3e4bf2f494234626c9af6120d80de2775b25d94f53520, 0x80d7651cf280dcf5d94d4811a435af610e30100280dd76c97651cf238ce1180330ca0d80de2, 0x38ce10bc071e297004a2a580140e9573daf38dcf6c9af5d8f2835e2775cf6c94d4811a434e3, 0x80ab2a9873ce35d8f24811a011af6117673db26bd84835e2775b280d4780dcf53d4d4811d, 0x775b25d91a80e0173d47480e35351d3865944d1149122535475191d384bf2f494234601742d, 0x3c83280e015351d45c620612da6c011469a1800cfb29973d2038daf6118273db26bd763c9e2, 0x490f33c8cc32603805605794f535244891d45ce380e0151cf33c8e380e01535474912247517, 0x3c92448a0380547518bf2f494965605794f53546480cc3ccf2488c980e015815e53d4d51d46, 0x480e32fc940f8f248946078cda74010da9c73d82789dd73da3689825d8e3611cf68da25d8f3, 0x735a36894f53520474f3844400f82f0100268da238c3e032b3a7e200bc040083e3c92251d46, 0x68da238c3e68da23c92253d4d51d464911d45d162fcbd248891607f0fc6e186af60a03805cf, 0x491224811d44ce33c92280e0151d462fc942f48d17432935003f4f33c89c265244892047517, 0x51d462fcbd2508d90d605794f535244811d44cf33ca038054f5352244d113ccf280e0153d4d, 0x2fcbd2508d1805d0bc2d00a59519204750d38ce12fcbd2508d1805d0ce5944d4d4447049122, 0x259519204750d38ce12fcbd2508d1805d0bc2d01259519204750d38ce1]),
  (96605, [0xa600db56970178da5807d829580e0d80e0d80e0d80e0d73cfd38c8d80ddd3c8e33509c23402, 0x53520474fd38cb6940f26c1a260d824811d410fd3cdcf6c1a23f4e33c92244c601743202348, 0x3f4f3350b62708d1c20d80de273db0689836094f535494811d3f4f33509c8360373db06894f, 0x340273dce60d823ccd4348b627099234701885d108390420373dce6c1a260d8253d494811d, 0x608f33509c1803304002836036c1a253d4d52520474fd2d88d1885d108390cc70174390bc10, 0x400d3509c836036c1a253d4d4811d3f47018810008b623460174390c8100100d80dcf73983, 0x775ad64d920cc3204945a6410008b60cc321881000a0373dce60d823ccb623470174390cc32, 0x7773a6c011ee9a0ccb6180390cc600e410010022d8600cc3204a81a648d1c24d411013f5df, 0x3483e6c1a24101257a9f0e4330e41002c62a780149a9d00548a72513ccf248920475174589c, 0x6d1cf739a23c8146eea080e0d27183609b46ca0373dce53d4d4811d3ce200bc2d01002034d4, 0x5bea1834390400403583608d46d1b22709980dcf7394f5352047501844400f82f0b410034d4, 0x73dce411013ccf24881e466a32709902b3aa8a038349c2660353d242714d266513cdce3c818, 0x3ccf20b0540781702839ac20293504404f33c9cf73904404f33c92205214a924d411013ccf2, 0x2cc1093504404fd77ddd6c99f674d28802f0b404034d4349b46c9ce3c9cf739244891d41101, 0x688f21c06e6c1a2491224811d44d04404f33c94f5352244d111743293517458999c5b267cd4, 0x1c06e73dce4811d411013ccf21c06e73dce4811d411013ccf21c06e49122475131c2240cc32, 0x6c1a24811d3f4f3480fd38cb30cc2d00a374348f23460174400f8338b12047511411013ccf2, 0x2111003e0bc2d012452c442041b06898360920474fd3ccd4])
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem batch_8_ok : batch_8.all checkEntry = true := rfl

private def batch_9 : List (Nat × List Nat) := [
  (88477, [0x775d3749b268d7f5f5795414d48d1d3c8a02360774da35fd7d5414d48d224750f2808d04002, 0x340281dff7f5d3749cf68da25fd7d5414d48d1d3c8ef310c22809d234741c84683607819fd, 0x174460e4100088d1805d0cc320b4100340273da3688ef310c22808d1d0621805d118390bc10, 0x8a081e0674dd268da25fd7d5414d48d1d3c88d174390ca0774c3304002835dd2347418860, 0x48d1d3bced2ccb204006ad6950400281c32835dd234741885d0e41068da23bcc4308740cc10, 0x310741c860174400c8c25414d4c12d411021d060174400e4c20cc321d07274dd273dcd5414d, 0x874400f42f0b432408741c860174400f4330c82d035d3749cf73550535304b5234891d410ed, 0x8802f0b410034c4308e33882f0080cac69700484a581001bc4a54040083218804234741742d, 0x5410f38ca05f54d4362d551525353f4f4601742d010601740202ab0a600cdf2971d0602345d, 0x8c4308e21803204a4da65b2234c4309cf735a3389b2280741ca07819ff7f5d3749a36897f, 0x2801e0f69b00437a69b273dcd68ce3310c2388600c812b5e9923474850c4308e33883d0cc04, 0x5c060eab0688070369f02b77a780125e9d004e0a72385414d50d42281505350f434330c862, 0x551525414d4fd3d43d0d38ce2174400f43374dd273dcd5fd7d5414d48d1d38c3d7342d1801f, 0x38ce2174400c9d3749cf7357f5f55053523474e3174400f5cd3b6594c12d48d2274dd273dcd, 0x43c5d11042489422765c73523474ef3b4e3310c22cc3d734ed965304b523489d3735524fd3d, 0x1742d8b5505353943d0d1805d108338b5545493f1d17d4f6655353f4f50f4345d0cc329653f, 0x110425f54d434601742f0b4049954d4fd3d4e51d43d0d3bced2cc60174441082f0b40d2c860, 0x9954d4fd0f1805d]),
  (95799, [0x23c8d1905d0c83000c028360374d4d50d4145cc02f4b923c8d1905d0c9dd74d4d50c6c1885d, 0x749b0699836091f474f43c8dd0c00300a0d80e0274db0699435051d45d163d0ea374c02f4b9, 0x45cf4374c02f48f234641743280d83608f2835d26c1a6535223d1d345d836091d37603789d3, 0x74db06992280dd345e0d5351d3d0dd789d374983609170c00300a03809d3749b0699435051d, 0x68da23c8e338583608f43c9b0699174588f23464174300b40202a79a580140e953d0f260d82, 0x45d163a88f19062060d8a6cbd2345d004a1a68011469800c3001c78a5dd345d4d474f437671, 0x474f43760d78983608f43ca03809d3749b06994350517458c02f493881003f4f20c9b06992d, 0x6991d3d0dd60d823d0f280dd3749b0699435051745a352346202aa2a71d360d8245e036c1a6, 0x38c0ca929f00479a7a374c12d45d1624dd374917458c02481e2369d80dd37498360917835b0, 0x474f49711f475003f5df775d36c1ad68da24c12960d82401df775d3749b06b5a36891f47500, 0x11c16026b080943234640f86902b70a800ccbe9f60d826d1b274dd245d83609b2535d37491f, 0x300bd2709924c6c2651d1a6506d1b277ddd74dd26c9ad68da245d162709924c99474380c01f, 0x6c1a647517458f239c8f234628dd304b5174589374dd245d162f4928d48d188641a4f43c8e7, 0x608f280e0274dd26c1a650d4145d1623c645048d1742d00a7d749ad68da260d8245cf274dd2, 0x609df775d3749b06b5a36891d45cf238dd37491d45cf238dd3475173c8e378983474f43c8e3, 0x3c9d3749b0699174588f2346417620400fd77ddd74dd26c1ad68da260d1f47517400fd3c8e3, 0x38ce13d0f247d1d45d163d0dd23c8d1905d0c02d00e7d749ad68da247d1d3c8e338583608f4, 0x24d]),
  (92317, [0x400280d4f5352244cc43088d1805d1001083603775af6b5a35dd765ccfc3e4d02708d04002, 0x2800280d602d8b30c81000a0f83603781dd73daf6b5a35dd7653d4d44cf938c8d1805d10032, 0x4002835e0775cf735af6b5775d8ed38cc223460174402360374d4f5352244c9c2354d49122, 0x89c492035820d80dcf735af5dd4f5352244ced38cb6180402349c535244880280d602cc32, 0x5814f5351338cc2234601744000a0d80de0775cf735ad5d94f5352244ced2d8b32345d0c810, 0x5d8ef3b4c22cc100057fa560353d132352227002535240c80283603781dd73dcd6bdad5dd76, 0x5d94f535173bced2dcb623c8d1805d0f00aefa972349c5352480d60835e0775cf735af6b577, 0x3bced2dcb623c8d1805d0c80201c4da60105348d2712480d6000a0d80de0775cf735af6b577, 0xf0390c8b718033051f2a64102349c5352480d6000a0d80de0775cf735af6b5775d94f53517, 0xe4330c8b72d83c0e4330c8641888d01b41a723723c1e2ee9b0046da694d2360353d1723e1d, 0xc83c0327ca78011129d01c77a720d775d3535162712480d6083603775d353d4d45d168743c, 0x93cf25dcf345d16904b70f08e2045a13426066ad835e0775cf735ad5d8ed6bd773be1d0f039, 0x2045a13426066ad8360373dcd6bd7753d4d45ced38cb72d88f23460174398743c0e4322dc33, 0x2045a13426066ad83603781dd73dcd6bdad5dd7653d4d45d163b4e32dcb623c8d1805d0cc8e, 0x13426066ad83603781dd73dcd6bdad5dd7653d4d45d163b4e32dcb623c8d1805d0bc2d0108e, 0x8e2045a])
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem batch_9_ok : batch_9.all checkEntry = true := rfl

private def batch_10 : List (Nat × List Nat) := [
  (95606, [0x38ce21821d0b40400807d7e98176200bc0400807d7e97011b0a58046c29577543400e31885d, 0x45d0d77da34b117434e33885d0f4338420d77ddd68da164d0d38ce21805d0f4330c80eede99, 0x45d1623c6418815b5e9b00b0ca6943300bd23c8d1923823c8d581414a5172809e836035814d, 0x44da33f8e3388330c8641894324c92234620267ba720350cc02f49396d174590f434330c92c, 0x4b1a368517434fe38c3d0cda345d0d3f8e30f43368d0d3f8e30f43368d0d3f8e30f4334343d, 0x80e0250d414590f3888f23460174400f40eedea000ffca7e0350e374b129489175352945d0d, 0x68689775b268da183603789df74db46c92943ce30ce0d789d35052943ce33888d1805d0f433, 0x835e25352980e0d80e0d80e0d74d4d489179c5a76992c4a50f03ea7a8411ae2a060d82775a3, 0x60d824a4fe775d36c1a668da160d824a517789d36c1a64a52274d1774d4d4a51774d4d4a517, 0x1885d940e310268565432815e8420d77ddd68da13fa5b68517400fe265b0699304a517775a1, 0x4a52283603775d368da164d4d50d0f434e3388c02f4b923c8d224601742f0b402880330c864, 0x3888f234891805d0bc2d0123724c92234641892945cc02f49c4c1294891743d0d74d6053530, 0x6c1a64c1294891743d0d74d8360960535304a52283603775d368da164d775354345d0f434e3, 0x25b68517400fe27099]),
  (105715, [0x5353048d22400c330a0d7fddf775b268d825cd3f4f51337cdd2cc90234741c8700c01404810, 0x6c9a35cd50535303c0ed341825cd22348d02408d1d0700c01404a0d7fddd74db268d825cd50, 0x699a34f522374c223402240740c01474d73541303c0d0488c22408d1d0300501260a0d775d3, 0x775b268cdf374030080ab92970083001c25a58011ba95608902347474db25413060a10835dd, 0x4629b2408d01c26a68011669896d324b210835df775b46c99f675344c8d4348c330a10835df, 0x4b0fa78011ba9d00459a72594d210835ff7f5df775d369da65414d4b12948d224fd3d18c1e, 0x52a1a84140480cd0ea05ce1077da3904df30cc20501202ae4a7d82835df775b268cc23c0ed, 0xdc4400c10ab87260d82835df775a7699505352204abea89738420d7758277da7699505352c, 0x77ddd6d1b268d9f674c330a7d789ff7f5d369da64d123a25ff7f5df775a7699344c9291ac78, 0x4893f4f4639f59f674d4348c3975298420d77ddd6d19f6765b489505352c69d504c92c8420d, 0x775b268cdf3740300a594b12948d224fd3d965348420d7fdfd77ddd74da7699505352c4a523, 0x350d230cc277ddd6c9a337cdd96d324b210835df775b46c99f675344c8d4348c330a10835df, 0x21500e7d67d9d]),
  (144758, [0x68c043f8e3388600bc0a0b297176200bc0400807d7e9700fbba5803eee9557143400e31885d, 0x1906250d412788f1906250c9e23c641895950d412788f234641805d0b404008095be9860d82, 0x1743d0cd0d4b1a3684fe38ce21803203d61a64641740a6c29860d8268da15dcfe38ce28e08f, 0x791dd68da14c117434fe38c3d0cd0d68d2c434e31805d0f43383e0d791dd68da1434fe38c60, 0x4b1174588f1906205816a6c024c69a18010f8a9956543300bd23c8d1925c45d0d4c12e45d0d, 0x6c1ad68d83401b2835d65660f75d4323c173de9b83e0d80dd756543504c02f4938dd0d11042, 0x5653044d0d278600f4622815c791dd6c1ad68d83571594020f835e4775b24343d60d82400fe, 0x6853045d0d38ce20f6292809e23c8d1923823c8d174328e0938dd0d4c12e4b1174590d75dd6, 0x43d2e4890f4890f489d77595950d4143c8f23460174339710d271e4789dd74d304b917435a3, 0x1742f0b4049712943dd7759a36855950d414b90f434e33888f234601742f0b402885304b929, 0x97117435d77595950d414c10f4348f23460]),
  (87733, [0x18c1000a075f56b310c22408d1b4440400275da35f56b53d4d52520475193ccf2318440c810, 0x75dd6735a36896b5493f4f8f33c8c617c441042d0400283607775d75f56b54920448902346d, 0x68da25ad523ccf217c4410607805dd75dd65f56b53d20448902346d04002040c43080281e01, 0x759a36896b4fcf33c8631104181e01775d77596b4fd20448902346d18c10310c281dd7759cf, 0x309d768da23ccf21104181e01775d77594f481122346d75dd65f55204002040c430a07805d7, 0x3093f3c88d18c5d1054d491224750f2408d1d06d1104153d4d4811d3bced308b304006d9a95, 0x43d0e3ccf21d07118c62174441043253d4d4fd3e491224750f3bcc42408d1d071188440d032, 0x4f8902345f17434885244750f43844049b0a5c2d004bea582d040071e2959653e491224811d, 0x174441054f53520474ef3b4b32c82d0901414c060eab0688f33c92448a0781a0175dd65ad3f, 0x491224fd3e17c5d0d02d0622d18c62174441043253d4d4fd3e491224750f43890234741c45f, 0x216])
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem batch_10_ok : batch_10.all checkEntry = true := rfl

private def batch_11 : List (Nat × List Nat) := [
  (96598, [0x934e14019f674e3348b72d83c0e42f01008d229700fbba5802f4a9530a03774f2350b72705d, 0x2da374811d400fd3cdb0688fd38cf2489133f4e323c8d1805d0b40400807d7e9838c8d1c05d, 0x8360373d83609003f60d775cf67d9d3f4ed38cd22dcb60cc320466da6470174094f69838cb7, 0x1805d0f03903946a7803ff29d00aada686004c51a6470881003f4f238e0353d4d4911d400f2, 0x3ce5038c0eafa9f2d8107569e915b06899f60d823cdb068920474fd3ccfd38cb70ccfd38cb6, 0x3f4f33c8e14911d400fd67d9d3b4d2935003f4f36c1a26758360920474fd3cdb068920474fd, 0x5352244c703f4e33c94f5352244c70881003f4f26754f5352244cd22dcb617432914b788100, 0x3cdcf480fd3cdcf60d823f5dd73d9f674fd38cb72da503ccf26c1a249120475003f4f33c94f, 0x3f4e32dcb60bc2d012456c1a36899f674fd38ce12dcb60bc2d00a503ccf26c1a24811d410fd, 0x2503ccf26c1a24811d410fd3cdcf3f4f373d83608fd775cf67d9d]),
  (93466, [0x835ff775cf68d765411d3c8e3010027fddd73d4145cf23accc2f48f234891805d164330c806, 0x504e33309e0c82f01002835ff74db2541174548f190620da0d789dd74dcf68d76504e33309e, 0x74d5045d153c8e123c60010026bd84608e30cc326c9af5d8f918802835e2775b26bda361182, 0x9af6118238ccc300330c8ca7fdd36c9af541174548f19062835e2775b25d941278e3331ff, 0x329ff74db254117454f938c8f1803301002835dd6bd84608326c8e318a0d789413e4f227804, 0x3863723c8d1805d0b4040080ab929838cf2010e33842f01c26a5c011be96004b1a55af608cc, 0x6bd82775b26bd826c8cc329ff7f5d374950535174548f04b0fa6c010de9a1800ce6a993c8e3, 0x330627fdfd74dd268da25414d45d153acea26a5951d4545d15300bd24c922346202ae4a71d3, 0x176292709a23c8d192292709a23c8d174329654750517454c02f49c2304d1f03f1b861abd82, 0x2292709a23c8d1805d0b4048dc8f234601742d8a49c2688f23460]),
  (88037, [0x508c33089d23c8d1d064174400c814009d367d7d5e56f5414d5251f475193d0f2318480c814, 0x1c45d120400c82d00a0d81dd3745a65bd6e5414248d222748f1d05d100320b40281d9f5bd50, 0x67d9d30cc21001474d9f3d0f230cc20500281e05789db74dd16999f5bd6e48d223d0f223c74, 0x67cc330840050f43ca07815d3745a76999f5bd234888f1d071009e26c9505089d100320b402, 0x30cc2100143d0f281e0574dd15bd234888f1d0021c5d367d505089d100320b4026c99f789b2, 0x38ce21000c8fa9700549a580182a953099f3c9d36c99f5b922009e26c942274400c82d0099f, 0x3c9a64895281e055bd6e23c8d1922d5414d4fd3e1d01846699004b1a6040033c5a5e203d0ed, 0x6317d5414d47d1d3c0ed38ce20f48818c80128720c6af049d3745a76999f6755047cf030cc2, 0x1905d120140b64d37cdd04a654ed3911848551525bd6e23c8d1905d1223923c8d1d0711743d, 0x8b5505351f474f237cdd23c8d]),
  (87485, [0x69d7d5b552535434ed0f388330c81400a0769d7d5bd4d4ecc02f4b923c8d224641883605002, 0x388c02f4b923c8d224601743d0520d775d76c9a750d223d1dd75da75f5525354348814009d7, 0x5bd6d535435090f438c023c600ce07388bd2345d0f4330520d81e0175dd669da65bd4347cf4, 0x7596f50ce2300bd23c8d1805d0f607835dd75dd654943052073d20d81e0175dd6745a76997d, 0x1803381dd77594383607775d65f552534e22f48d1743d05004044f469da643d0e0ce0d81dd7, 0xb404874441051f474df3781401aa5a541481dd73d20d81ddd75dd669da65bd4343d0e3008f, 0x50e075360d78a073d0f283607819d7759d169da65bd6d50d4243d0e3008f1802f5b4bd2345d, 0x4ed3943d0e3008f180335b4bd2345d9350e3d0f237c441042f3c90e0080ca129700442a59d7, 0x8444447d1d37cde1742d008390c02005c0711ab08360781a0175dd674dd169da65bd6d50d42]),
  (87529, [0x2246d17c5d0d0320b41800a0775da35f573535494fd20448bf2f4b92408d224631883606002, 0x5ad3f4f8f33c85f0d02d060028360775dd56a9a35f5735c93f4f920448f33c8bf2f4b92408d, 0x75db25f5732fc90789a33ccf2062075cd6b481122f48d1740275e0d81de275dd56adaa68da1, 0x480f3061a375db23ca0d81de275dd55cd3f4f9122fcbd2408d17c5d0d02d00a0768d7383607, 0x75dd55cd3f4f8bf2f4902345f174340b4015229600507a56076c9a35cc1881de26c9a36857d, 0x755ab6a9735c93f4f8bf2f4902345f17434874741c45d1104153d4d4750f4380c9069783607, 0x4f91d43d0e1d07117c3204a0ca64010da9881d7381dd75f5e268da13ccf20612448a0d81dd7, 0x43d0e110410c8891907b158730f6af81e0575dd56adaa5cd725ad694fd3e2fcbd2408d18e59, 0x859244893f4f85f174340b418874741c45d1104153d4d4890b4264d])
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem batch_11_ok : batch_11.all checkEntry = true := rfl

private def batch_12 : List (Nat × List Nat) := [
  (96543, [0x1b80300a0d80e02775d973db06894f53524481113f4f239cc82f4902348917c5d164340c806, 0x739a260d823f4e7320bd2709217c340c80683603789cf6c1a260d8253d4d481113f4e7320bd, 0x481113f4bd2486e0089017c340c8c880dcf739b060d4f53520444f32f4922406e6080280dcf, 0xca0d80da253d4d481113f4bd2486e00a0373dce60d8239cc82405f0d032836036c1a253d4d, 0x53d4d4811d39ce517c0ce669900437a603001c25a5c012c29500a0373dce60d823ccc824034, 0x39ce51aa4d45d1539ce52408d18c621743202ae5a6a03834bd60d826c8c82709a80e0273dce, 0x2346c1a8630e0540a82305809ac003009b46c89c26832320c580e027edf973dce53d4d4811d, 0x21d1b06a17c5d0c02d8746c1a85f174348746c1a85f1742d00a4d45d15444e739490]),
  (93974, [0x835fd789dd74dcb67d7230cc22808d1b03e835ff775cb5414d5251f475193d0f2318a01b05d, 0x2dcb52808d1b06a1882f01002835ff7f5dd74dd26c9505354947d1d3d0e12808d0f82f01002, 0x610a01b06a0bc04009ff74d9f679725414d47d1d3c0e130ca02343e335845c9d367d9e61172, 0x3348d0f8a07fdd35c95047ca00bc04611d367d9e30c6c1a802835fd7754d474f0384cd2343e, 0x47d1d3c0ed2dcb50bc07096970046ea58012c29574c6c1a802835ff789dd74d4d47d1d3d0e1, 0x394b72d460174330c82d0100202ae4a61d3774a023404608a01b06a7fdfd74dd267d9e5414d, 0xcc6e186af2786c1a804008a0255ff7f5d3749cb7259f679505351f474f03b4b72d43a904e7, 0x2110f03a0bc2d012110f03a0bc2d904e7394e12dcb51805d0f08c1307e]),
  (97497, [0x2808d1c002835d360d824f4a0234691001400a0d7fddd67d9d5ccf03b4d4348d02808d05002, 0x1b06900a0d7fddd74dad68d23488ed38c400c80274d43488a02346c0ca0d7fdd350d133b4e3, 0x6752230ca0009ff74d835414d4c123488e3280400c9d367d825cd50535434f53030cc22408d, 0x280400083200a0d7fdd3489132346c1a43253543488ed3088d1c0a060d8254130835df7759f, 0x50d3d4c0e31018360802835ff775d367d9d48d2230cc22808d1a45d0c86c5414d50d303b4e3, 0x2800274d504f5302808d1a4321b20d7759d609504c0ed309837fdd367d3d48d2230ca074d50, 0xc8902346c8420d77ddd67582374c260ddf67cc337e4139ce617c5d0c02d01aa5a58011ea95, 0x8acdd17c5d0c02d0501200c6b1e03711003042ae2408d17434]),
  (160886, [0x1805d9c5775d4fa38ce21003d0bc0400808d229700fbba5803eee956c9ad4c1173f0e31885d, 0x74dd245d152708f234641805d0260da61154c1e0775b36bdad5dd753e8e33882f01009cc697, 0x3e9af611b36c9d37492d45d1538ce223c8d1805d0ce5c781dd6cdaf6b5825dd753e8e338a7d, 0x6bdad5d4fc3e9af6b5845d5af6b5845d4fc389af6b5845d4fc6bdad611825dd75388fc608fc, 0x23c8d1805d0bc2d0127d74dd26cdaf6b5775d52d45d1538ce223c8d1805d0bc2d00a5c781dd, 0x27d74dd26cdaf6b5775d52d45d1538ce2]),
  (91495, [0x53547835dd74d4d474df37403775d344c5f0c80fa9e9900bd2a6002f4a95775473f0df1885d, 0x44c1121a99775d351d132fcbd2408d18e352346c1a4fc3e4cc2f49424984609603320d80db2, 0x5dd1d3f0e637cdd775d344cfc39a59474df3740353547518bf2f4942408d0c8098369a775d3, 0xe4d448df37463174340c82d00c02854fc3c91344863854fc398df37470051dd74daf6b582, 0x935133e4df17c5d0c02d05012]),
  (156775, [0xb29637e5c46d1a444bf2f4902345f174300b40201f5fa5802f4a956c9ad4c11b3e0df1885d, 0xd8a98008df0c003026daa5c5d971e4775b26c1ad5fd7d52d4a37c0300808a6697174300b40a, 0x468bf2f4902345d9711b469112fcbd2e49023463938e7398df3755252cf83985f04238a6401, 0x528f537c14048039f5b06b5a35fd7d52d4a37cdd9f5d37492d46d1a2fcbd2408d174349711b, 0x9c5a35fd7d5dd4b]),
  (222311, [0xa58df8b1344c91b444bf2f4902345f174300b40201f5fa5802f4a956c9ad4d11b3e0df1885d, 0xc02d050123e0f539ce637cdd3e0e617c1033a9900846a60df00c3002846a5c5d0c02d0282c, 0x2f4902345f174349751b444bf2f4b92408d18c5d0b4029751b444bf2f4b92408d18e2b17c5d, 0x5f57752d4a3d4df0501200e15400fe6d1b26b5a35fd7d52d4a37cdd874701b9344c91b444bf, 0x27168d7f]),
  (156967, [0x4025a6401ae6986b5a3008e717c30024c7a5c5d0c02d02926a5802f4a956c9ad4c11b1885d, 0x46d1a408e72fcbd2408d18c5d0b4029711b469112fcbd2408d18e5c781dd6cdad68d0239c5f, 0x6c9b06b57f5f5524ddad5fd7d54937909304b5e0775b36b5a3408e717c5d9f5d36cdad68d30, 0x2424c12d781dd6cdad68d0239c5f174300b65c791dd]),
  (141154, [0x835d7759af6b5825cd59535434810d400e3340b62803c0e4106bdad609735714d50cd0308b7, 0x2808d1900400a0f8360375dd35654d50d204750f435003c8e32d8a0234640f0390400400a0f, 0x238811684d09819ab51d44d02400e33420d759593c88d1890d1920f75d43481003ccf2]),
  (91511, [0x775d345ddd74d4d475175351d37cdd8a45f174300b40202348a5802f4a95775433f0df1885d, 0x609775d960535304751737cdd83603775b26bdad609775d94d474fc3ca0d80ddd74d4d4c20d, 0x8a45f174300b41404803854fc3e4f2271dd74daf6b584]),
  (206183, [0x5351d37cdd8b560579474f4bf2f4902345f174300b40201f5fa5802f4a95581473f0df1885d, 0x501200e153f0f2330c92f4941c0625814d51d46488cc324bd25092836035814d51d4633160, 0x935133e4df17c5d0c02d])
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem batch_12_ok : batch_12.all checkEntry = true := rfl

private def batch_13 : List (Nat × List Nat) := [
  (93526, [0x609733c8e3340b6176442dcb60f0390bc0402348a5c02f4a9600bd2a54d0308f2340b72805d, 0x910b72d82f0b404910b72d82f0b4028e08f234601743c0e55053523474e3340b62808d1743c]),
  (156983, [0x68d2d45d1539c9c268932346217c30024c6a5c5d0c02d02926a5802f4a956c9ad4c1171885d, 0x8a45f174300b65c791dd6c9b06b57f5f5524ddad5fd7d549378a45f1767d74dd26cdad]),
  (91305, [0x2245f174340c82d05002775af6b5a75ed7a5dd474a1253f0bf2f4b92408d224631883605002, 0x99de0775d370daf6b5a75ed7a5dd475193d47d1d3d0f237cbf2f4b92408d]),
  (156790, [0x38ce20bc09cc6971805d938e3388400f42f01008d229700bd2a5802f4a956c9ad3e0e31885d, 0x24e38ce20bc2d0124e38ce20bc2d00a7d6c1ad5fd7d52d4a38ce20ce4e]),
  (91517, [0x43cfc3888f234601743d775d36bdad6097743cfc388330ca037754343cfc23c8d2246418836, 0x28980ddd74d414890f4348d1743d0ce0d80ddd74daf6b5825dd4d50d22]),
  (156791, [0x2346417c5d0c02d02731a58df8a45f174300b40202348a5802f4a956c9ad4c1173e0df1885d, 0x22917c5d0c02d0501200e5c781dd6cdb06b57f5f54b528df8dc8f]),
  (140647, [0x4c11d37cdd934df37414048fc3c92e44c5f174300b40202348a5802f4a95571473f0df1885d, 0x24d44cf937c5f174300b414048038d48d1c062174cc1c14d]),
  (91510, [0xce4f38ce20bc09cc6971805d93ce3388400f42f01008d229700bd2a5802f4a953f0e31885d, 0x24f38ce20bc2d0124f38ce20bc2d00a203f0f938ce2]),
  (140662, [0xce4f38ce20bc09cc6971805d93ce3388400f42f01008d229700bd2a5802f4a953f0e31885d, 0x24f38ce20bc2d0124f38ce20bc2d00a203f0f938ce2]),
  (91765, [0x18d605353f4c090234698420d775d36bdad609735351f474f43b4d030a0d775d35353f340c2, 0x2291c06918c625414d4fd1d3d0f22408d1c069]),
  (144743, [0x2408d1c14d51d304b92944cbf2f4902345f174300b40202348a5802f4a9557147400df1885d, 0x25037cdd0501200e5037cdd90cbf2f494]),
  (93365, [0x78ddd74d23488c4308400c810835ff775af6b5a35dd765cd3f4f5133f0f9340741c8700c810, 0x25c48d1d3bced308b304002]),
  (144742, [0xbc2d00a291805d8746318860174400f42f01008d229700bd2a5802f4a9557147400e31885d, 0x2291805d0bc2d012291805d]),
  (140663, [0x8d49c265304891d45d4d4c11d37cdd8a45f174300b40202348a5802f4a95571433f0df1885d, 0x8a45f174300b41404803]),
  (93337, [0x6b5a35dd765cd1d44cef3b4c4308b317c5d0d02d04002775af6b5a35dd765ccfc3e4d004002, 0x971e0775d373daf]),
  (92503, [0x2c41003802775cf6bdad609735c920474f33b4d0308b32c430040d0308b3340c2774f2340b3, 0x2513cced308b3]),
  (91494, [0x12291805d0bc2d00a291805d93ce3388400f42f01008d229700bd2a5802f4a953f0e31885d, 0x2291805d0bc2d]),
  (140646, [0x12291805d0bc2d00a291805d93ce3388400f42f01008d229700bd2a5802f4a953f0e31885d, 0x2291805d0bc2d]),
  (156774, [0x12291805d0bc2d00a291805d938e3388400f42f01008d229700bd2a5802f4a953e0e31885d, 0x2291805d0bc2d]),
  (91749, [0x1905d100320b4100094d50d1f474f43c8ed38cd03088f23464174400c81053543340c210032, 0x23823c8d]),
  (93533, [0x475003e4f238c330c94d50d23488a0234621805d101505354348d1d3c8e32808d3c8e32808d, 0x259]),
  (91703, [0x50d4123c8d1905d0c83000a0d80ddd74d4d50d4145c8f2346417432835dd74d4d50c6c1885d, 0x268]),
  (92447, [0x289809dd73d5d53d4d4911139c6e83603775cf53d4d491113c8e717c5d164340c806]),
  (93555, [0x214340c22ccb1041303c8d0308b3775d348d22340c27753f4f5133c8d02cc741c870]),
  (95607, [0x22917c5d0c02d0501200e5037cdd8a45f174300b40202348a5802f4a95400df1885d]),
  (93554, [0x2442d83c611825ccd0309b23c9d348d22340c27753f4f5133c8d02dc741c870]),
  (44342, [0x8a4a02788f23464189e0775d96cdb261943505043c8a02789c1885d]),
  (43111, [0x9711b468bf2f49423470781dd765b36c98646d1a45cc83149c1885d]),
  (108583, [0x940ef3b8bf2f4942346c6c1ad6a583609563bcee3acc4304981885d]),
  (43110, [0x9711b468bf2f49423470781dd765b36c98646d1a45cc83149c1885d]),
  (44374, [0x910b60f9846097341101384d6340c2781dd765b36c986410f2340b7]),
  (108582, [0x940ef3b8bf2f4942346c6c1ad6a583609563bcee3acc4304981885d]),
  (104675, [0x2688420d80ddf775b268d4f5354345d1337cdd270991c01404810]),
  (97650, [0x220400f43c8ed38cc2400f248d223093f4f5133c8d42dc741c870]),
  (91573, [0x904fc3c9dd74d2347513775af6b5a35dd765cd4d4fd1d3f0f9]),
  (44150, [0x8a4a02788f23464189e0775d96cdb261943504a02789c1885d]),
  (109622, [0x8a49c2688f23464189b06b5a960d82559174549c268981885d]),
  (44375, [0x2442cc10611825ccd6340c2781dd765b36c986410f2340b3]),
  (31079, [0x965464c1222fcbd2508d1d14751943488cc324a01885d]),
  (44343, [0x87464189e0775d96cdb261943505043c8a02789c1885d]),
  (75177, [0x8b45f174340c82d050025353f4b129400631883605002]),
  (80231, [0x965464c1222fcbd2508d1d14751943488cc324a01885d]),
  (92695, [0x9a14f535204750483603775cf53d4d52520475193ccf2]),
  (31071, [0x8acdd1c803009545413d4b513410df17c5d164340c806]),
  (92262, [0x874631891a2fcbd250922347046d1a45cc83149c1885d]),
  (92454, [0x874631891a2fcbd250922347046d1a45cc83149c1885d]),
  (96551, [0x9351a400f22fcbd2508d1c11b469173c8c83149c1885d]),
  (26025, [0x8b45f174340c82d050025353f4b129400631883605002]),
  (32090, [0x971cd4b522475174110238c8f234891805d164330c806]),
  (76134, [0x87463189462fcbd250922347451d4650ccc324a01885d]),
  (81242, [0x971cd4b522475174110238c8f234891805d164330c806]),
  (88535, [0x874741c85d5414d48d22474df37474174300b41404810]),
  (96358, [0x874631891a2fcbd250922347046d1a45cc83149c1885d]),
  (26982, [0x87463189462fcbd250922347451d4650ccc324a01885d])
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem batch_13_ok : batch_13.all checkEntry = true := rfl

private def batch_14 : List (Nat × List Nat) := [
  (80223, [0x8acdd1c803009545413d4b513410df17c5d164340c806]),
  (97370, [0x8dc8f23460174400f5003f8e3234891805d164330c806]),
  (27223, [0x22d17c5d0c02d0400e5414d52523488d4308b31b05d]),
  (96550, [0x220400f22fcbd2508d1c11b469173c8c83149c1885d]),
  (31078, [0x2214c1222fcbd2508d1d14751943488cc324a01885d]),
  (80230, [0x2214c1222fcbd2508d1d14751943488cc324a01885d]),
  (87717, [0x2594750f110420c94f535494811d464f33c8c611032]),
  (76375, [0x22d17c5d0c02d0400e5414d52523488d4308b31b05d]),
  (44151, [0x87464189e0775d96cdb261943504a02789c1885d]),
  (92515, [0x850d0308b33c8d030917459133c8d02cc9c26470]),
  (44402, [0x944e7398e1781dd765b36c98644d043c8741c870]),
  (93471, [0x8d48d1b0f239ccc2f4902348917c5d164340c806]),
  (27999, [0x8d48d1c12244cd02f4902348917c5d164340c806]),
  (109623, [0x87464189b06b5a960d82559174549c268981885d]),
  (44127, [0x93ce7398df37403009863f0df17c5d164340c806]),
  (109874, [0x914bb2e8b56c1ad6a5836095639cd4308701b86c]),
  (40310, [0x8a4a42888f234641896f5b530488a4288a01885d]),
  (77151, [0x8d48d1c12244cd02f4902348917c5d164340c806]),
  (88482, [0x935234891d3bced38cb72d8b32809d1d03c0e410]),
  (89522, [0x8b1244891d3bced38cb72d8b31e0761d03c0e410]),
  (26983, [0x22917432250922347451d4650ccc324a01885d]),
  (76127, [0x22b3747200c025513d400df17c5d164340c806]),
  (87465, [0x22d17c5d0d0320b4140094d4fc631883605002]),
  (88485, [0x24d48d222809d5414d50d424fd22474a027474]),
  (89494, [0x2111104249122474ef3b4e32dcb62cc3c0e410]),
  (92455, [0x22917432250922347046d1a45cc83149c1885d]),
  (28022, [0x2200cc32400f2190624890038ca4288a01885d]),
  (76135, [0x22917432250922347451d4650ccc324a01885d]),
  (87527, [0x24d44d1242d0937c6d18c62174300b41805814]),
  (93279, [0x24f39ce637cdd00c023f0df17c5d164340c806]),
  (79479, [0x21500c02408f237c320c014410f237c701885d]),
  (80357, [0x2595093f4b5234891d3c0ed360d6350a027474]),
  (92255, [0x22b3746e00c02491113f0df17c5d164340c806]),
  (96359, [0x22917432250922347046d1a45cc83149c1885d]),
  (30327, [0x21500c02408f237c320c014410f237c701885d]),
  (77174, [0x2200cc32400f2190624890038ca4288a01885d]),
  (96351, [0x22b3746e00c0249111400df17c5d164340c806]),
  (157475, [0x2374c12d47517271e0775b36c9ad67d3047517]),
  (26975, [0x22b3747200c025513d400df17c5d164340c806]),
  (31205, [0x2595093f4b5234891d3c0ed360d6350a027474]),
  (92263, [0x22917432250922347046d1a45cc83149c1885d]),
  (96611, [0x2374911d400f253d4d50d17459133c89c26470]),
  (81270, [0x880330c8f2190624890438ca4288a01885d]),
  (32118, [0x880330c8f2190624890438ca4288a01885d]),
  (87478, [0x874400f4330c8e3388df19062174400f414]),
  (93494, [0x8a4a02788f2346418943504a02789c1885d]),
  (109682, [0x940f26c1ad6a5836095644d1139c701b86c]),
  (44403, [0x97122781dd765b36c9864fd3d44c741c870]),
  (97590, [0x8a4a02788f2346418943504a02789c1885d]),
  (109875, [0x940f26c1ad6a5836095644d1139c701b86c]),
  (93341, [0x96543508a02748f23460174403f0f92808d]),
  (97562, [0x881003f4f23ac8f234891805d164330c806]),
  (109683, [0x940f26c1ad6a5836095644d1139c701b86c]),
  (44405, [0x97122781dd765b36c9864fd3d44c741c870]),
  (79463, [0x8a45d0c8300b414410f237c94234701885d]),
  (43302, [0x2424911d46d1a45d043c8c83149c1885d]),
  (97375, [0x25037cdd00c02400df17c5d164340c806]),
  (43303, [0x2424911d46d1a45d043c8c83149c1885d]),
  (39270, [0x2435514d51d4650d30488cc324a01885d]),
  (77146, [0x220400fd38c8f234891805d164330c806]),
  (88470, [0x24d48d22474ef3b4e32dcb62cc3c0e410]),
  (88547, [0x2594fd234891d37cdd2809d1d01404810]),
  (27994, [0x220400fd38c8f234891805d164330c806]),
  (39271, [0x2435514d51d4650d30488cc324a01885d]),
  (26470, [0x8a45d1003d400f238c94234741885d]),
  (40435, [0x8b1244891d37cdd1e0761d01404810]),
  (75622, [0x8a45d1003d400f238c94234741885d]),
  (140134, [0x8a45d1003d3f0f238c94234741885d]),
  (40282, [0x9712245c8f234891805d164330c806]),
  (81397, [0x8b1244891d3c0ed360d6350781d874]),
  (141094, [0x99d4751920468bf2f494234701885d]),
  (40407, [0x8b1244891d37cdd174300b41404810]),
  (93302, [0x880330c864188fc38ca02789c1885d]),
  (32245, [0x8b1244891d3c0ed360d6350781d874]),
  (44314, [0x944f23ac8f234891805d164330c806]),
  (97398, [0x880330c8641890038ca02789c1885d]),
  (141095, [0x99d4751920468bf2f494234701885d]),
  (80471, [0x2462cc10781d248d223d8d8308b3]),
  (31319, [0x2462cc10781d248d223d8d8308b3]),
  (97629, [0x23823c8d1805d101003c8e32808d]),
  (26215, [0x8742d05012400f237c701885d]),
  (32217, [0x8b1244891d44cf03b4d8358d4]),
  (108834, [0x8d8f43b4eb39cd4308982546c]),
  (205415, [0x8742d050123f0f237c701885d]),
  (23015, [0x8b86d18c62174300b41805814]),
  (26231, [0x8742d05012400f237c701885d]),
  (75367, [0x8742d05012400f237c701885d]),
  (88295, [0x8b46d18c62174300b41805814]),
  (75383, [0x8742d05012400f237c701885d]),
  (35303, [0x8b86d18c62174300b41805814]),
  (43365, [0x8dd244751744d043c89c26470]),
  (81369, [0x8b1244891d44cf03b4d8358d4]),
  (96610, [0x881003c917459133c89c26470]),
  (108835, [0x8d8f43b4eb39cd4308982546c]),
  (39143, [0x8b46d18c62174300b41805814]),
  (72167, [0x8b86d18c62174300b41805814]),
  (24055, [0x21d19062174300b41805814]),
  (28085, [0x22c49122475003f4781d874]),
  (39263, [0x25c4891317c5d164340c806]),
  (40183, [0x21d19062174300b41805814]),
  (75197, [0x2210cc324b1294006418836]),
  (76197, [0x24d48d22475003f4a027474]),
  (97567, [0x2503c8e717c5d164340c806]),
  (39397, [0x2595093f4c122474a027474]),
  (40287, [0x25c4891317c5d164340c806]),
  (26045, [0x2210cc324b1294006418836]),
  (27045, [0x24d48d22475003f4a027474]),
  (36343, [0x21d19062174300b41805814]),
  (40437, [0x24d448f24c122474781d874]),
  (44319, [0x2513c8e717c5d164340c806]),
  (77237, [0x22c49122475003f4781d874]),
  (91325, [0x2210cc324a1253f06418836]),
  (81247, [0x25c4891317c5d164340c806]),
  (32095, [0x25c4891317c5d164340c806]),
  (39395, [0x25c48d22474df3741404810]),
  (87543, [0x21d19062174300b41805814]),
  (97591, [0x87464188a02789c1885d]),
  (32119, [0x87464188a4288a01885d]),
  (81271, [0x87464188a4288a01885d]),
  (91943, [0x8a45d0c894234701885d]),
  (28023, [0x87464188a4288a01885d]),
  (40311, [0x87464188a4288a01885d]),
  (87655, [0x8a45d0c894234701885d]),
  (93303, [0x87464188a02789c1885d]),
  (93495, [0x87464188a02789c1885d]),
  (77175, [0x87464188a4288a01885d]),
  (91687, [0x8a45d0c8942346c1885d]),
  (97399, [0x87464188a02789c1885d]),
  (77654, [0x2210e524488d4308b7]),
  (89497, [0x22c491224751304002])
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem batch_14_ok : batch_14.all checkEntry = true := rfl

private def batch_15 : List (Nat × List Nat) := [
  (91763, [0x2412c410038d0308b3]),
  (23990, [0x23a234641885d1003d]),
  (79337, [0x24d449044090018c62]),
  (28502, [0x2210e524488d4308b7]),
  (73142, [0x23a234641885d1003d]),
  (89270, [0x239234641885d1003d]),
  (87462, [0x21d18c62174400f414]),
  (72102, [0x874631885d1003d]),
  (22950, [0x874631885d1003d]),
  (88230, [0x874631885d1003d]),
  (44377, [0x9f5cf6cdb23c8e7]),
  (93274, [0x880fc3e4e30cc32]),
  (44381, [0x9f5cf6cdb23c8e3]),
  (28057, [0x25947513400fd]),
  (44122, [0x2513e4e30cc32]),
  (28061, [0x2594750f400fd]),
  (76189, [0x2594750f400fd]),
  (77209, [0x25947513400fd]),
  (77213, [0x2594750f400fd]),
  (27037, [0x2594750f400fd]),
  (40409, [0x22c4c12247513]),
  (28503, [0x850d4308b3]),
  (205671, [0x854fc3c8df]),
  (75623, [0x855003c8df]),
  (206435, [0x8e16053543]),
  (77655, [0x850d4308b3]),
  (140135, [0x854fc3c8df]),
  (26471, [0x855003c8df]),
  (141155, [0x850d0308b3])
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem batch_15_ok : batch_15.all checkEntry = true := rfl

private def allCertEntries : List (Nat × List Nat) :=
  batch_0 ++ batch_1 ++ batch_2 ++ batch_3 ++ batch_4 ++ batch_5 ++ batch_6 ++ batch_7 ++ batch_8 ++ batch_9 ++ batch_10 ++ batch_11 ++ batch_12 ++ batch_13 ++ batch_14 ++ batch_15

private def allCertKeys : List Nat :=
  allCertEntries.map Prod.fst

private lemma allCertEntries_ok : allCertEntries.all checkEntry = true := by
  simp [allCertEntries, batch_0_ok, batch_1_ok, batch_2_ok, batch_3_ok, batch_4_ok, batch_5_ok, batch_6_ok, batch_7_ok, batch_8_ok, batch_9_ok, batch_10_ok, batch_11_ok, batch_12_ok, batch_13_ok, batch_14_ok, batch_15_ok]

private def certKeyTree : KeyTree :=
  (.node 88295 (.node 44151 (.node 32090 (.node 27223 (.node 26231 (.node 24055 (.node 23015 (.node 22950 .leaf .leaf) (.node 23990 .leaf .leaf)) (.node 26045 (.node 26025 .leaf .leaf) (.node 26215 .leaf .leaf))) (.node 26982 (.node 26471 (.node 26470 .leaf .leaf) (.node 26975 .leaf .leaf)) (.node 27037 (.node 26983 .leaf .leaf) (.node 27045 .leaf .leaf)))) (.node 28502 (.node 28023 (.node 27999 (.node 27994 .leaf .leaf) (.node 28022 .leaf .leaf)) (.node 28061 (.node 28057 .leaf .leaf) (.node 28085 .leaf .leaf))) (.node 31078 (.node 30327 (.node 28503 .leaf .leaf) (.node 31071 .leaf .leaf)) (.node 31205 (.node 31079 .leaf .leaf) (.node 31319 .leaf .leaf))))) (.node 40287 (.node 39143 (.node 32217 (.node 32118 (.node 32095 .leaf .leaf) (.node 32119 .leaf .leaf)) (.node 35303 (.node 32245 .leaf .leaf) (.node 36343 .leaf .leaf))) (.node 39395 (.node 39270 (.node 39263 .leaf .leaf) (.node 39271 .leaf .leaf)) (.node 40183 (.node 39397 .leaf .leaf) (.node 40282 .leaf .leaf)))) (.node 43111 (.node 40409 (.node 40311 (.node 40310 .leaf .leaf) (.node 40407 .leaf .leaf)) (.node 40437 (.node 40435 .leaf .leaf) (.node 43110 .leaf .leaf))) (.node 44122 (.node 43303 (.node 43302 .leaf .leaf) (.node 43365 .leaf .leaf)) (.node 44150 (.node 44127 .leaf .leaf) .leaf))))) (.node 77213 (.node 75197 (.node 44381 (.node 44343 (.node 44319 (.node 44314 .leaf .leaf) (.node 44342 .leaf .leaf)) (.node 44375 (.node 44374 .leaf .leaf) (.node 44377 .leaf .leaf))) (.node 72102 (.node 44403 (.node 44402 .leaf .leaf) (.node 44405 .leaf .leaf)) (.node 73142 (.node 72167 .leaf .leaf) (.node 75177 .leaf .leaf)))) (.node 76189 (.node 75623 (.node 75383 (.node 75367 .leaf .leaf) (.node 75622 .leaf .leaf)) (.node 76134 (.node 76127 .leaf .leaf) (.node 76135 .leaf .leaf))) (.node 77151 (.node 76375 (.node 76197 .leaf .leaf) (.node 77146 .leaf .leaf)) (.node 77175 (.node 77174 .leaf .leaf) (.node 77209 .leaf .leaf))))) (.node 81369 (.node 80230 (.node 79337 (.node 77654 (.node 77237 .leaf .leaf) (.node 77655 .leaf .leaf)) (.node 79479 (.node 79463 .leaf .leaf) (.node 80223 .leaf .leaf))) (.node 81242 (.node 80357 (.node 80231 .leaf .leaf) (.node 80471 .leaf .leaf)) (.node 81270 (.node 81247 .leaf .leaf) (.node 81271 .leaf .leaf)))) (.node 87543 (.node 87478 (.node 87462 (.node 81397 .leaf .leaf) (.node 87465 .leaf .leaf)) (.node 87527 (.node 87485 .leaf .leaf) (.node 87529 .leaf .leaf))) (.node 87733 (.node 87671 (.node 87655 .leaf .leaf) (.node 87717 .leaf .leaf)) (.node 88230 (.node 88037 .leaf .leaf) .leaf)))))) (.node 96351 (.node 92325 (.node 91510 (.node 89494 (.node 88485 (.node 88477 (.node 88470 .leaf .leaf) (.node 88482 .leaf .leaf)) (.node 88547 (.node 88535 .leaf .leaf) (.node 89270 .leaf .leaf))) (.node 91325 (.node 89522 (.node 89497 .leaf .leaf) (.node 91305 .leaf .leaf)) (.node 91495 (.node 91494 .leaf .leaf) (.node 91497 .leaf .leaf)))) (.node 91765 (.node 91687 (.node 91517 (.node 91511 .leaf .leaf) (.node 91573 .leaf .leaf)) (.node 91749 (.node 91703 .leaf .leaf) (.node 91763 .leaf .leaf))) (.node 92255 (.node 91943 (.node 91942 .leaf .leaf) (.node 92005 .leaf .leaf)) (.node 92263 (.node 92262 .leaf .leaf) (.node 92317 .leaf .leaf))))) (.node 93365 (.node 92515 (.node 92502 (.node 92454 (.node 92447 .leaf .leaf) (.node 92455 .leaf .leaf)) (.node 92509 (.node 92503 .leaf .leaf) (.node 92514 .leaf .leaf))) (.node 93302 (.node 93274 (.node 92695 .leaf .leaf) (.node 93279 .leaf .leaf)) (.node 93337 (.node 93303 .leaf .leaf) (.node 93341 .leaf .leaf)))) (.node 93555 (.node 93495 (.node 93471 (.node 93466 .leaf .leaf) (.node 93494 .leaf .leaf)) (.node 93533 (.node 93526 .leaf .leaf) (.node 93554 .leaf .leaf))) (.node 95613 (.node 95606 (.node 93974 .leaf .leaf) (.node 95607 .leaf .leaf)) (.node 95861 (.node 95799 .leaf .leaf) .leaf))))) (.node 109623 (.node 97562 (.node 96610 (.node 96550 (.node 96359 (.node 96358 .leaf .leaf) (.node 96543 .leaf .leaf)) (.node 96598 (.node 96551 .leaf .leaf) (.node 96605 .leaf .leaf))) (.node 97398 (.node 97370 (.node 96611 .leaf .leaf) (.node 97375 .leaf .leaf)) (.node 97497 (.node 97399 .leaf .leaf) (.node 97525 .leaf .leaf)))) (.node 105689 (.node 97629 (.node 97590 (.node 97567 .leaf .leaf) (.node 97591 .leaf .leaf)) (.node 97651 (.node 97650 .leaf .leaf) (.node 104675 .leaf .leaf))) (.node 108834 (.node 108582 (.node 105715 .leaf .leaf) (.node 108583 .leaf .leaf)) (.node 109622 (.node 108835 .leaf .leaf) .leaf)))) (.node 144743 (.node 140647 (.node 109875 (.node 109683 (.node 109682 .leaf .leaf) (.node 109874 .leaf .leaf)) (.node 140135 (.node 140134 .leaf .leaf) (.node 140646 .leaf .leaf))) (.node 141095 (.node 140663 (.node 140662 .leaf .leaf) (.node 141094 .leaf .leaf)) (.node 141155 (.node 141154 .leaf .leaf) (.node 144742 .leaf .leaf)))) (.node 157475 (.node 156790 (.node 156774 (.node 144758 .leaf .leaf) (.node 156775 .leaf .leaf)) (.node 156967 (.node 156791 .leaf .leaf) (.node 156983 .leaf .leaf))) (.node 206183 (.node 205415 (.node 160886 .leaf .leaf) (.node 205671 .leaf .leaf)) (.node 222311 (.node 206435 .leaf .leaf) .leaf)))))))


set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem certKeyTree_subset : certKeyTree.toList.all (fun k => allCertKeys.any (fun y => Nat.beq k y)) = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem all_valid_covered : checkAllGrids certKeyTree.mem = true := rfl


private theorem all_valid_grids_certified (g : Grid) (hg : validGrid g = true) :
    ∃ l : List Nat, checkStream 5000 (initBoxes (decodeKey g.canonKey)) (0, l) = some (0, []) := by
  have hmem : certKeyTree.mem g.canonKey = true := validGrid_mem_of_checkAllGrids certKeyTree.mem all_valid_covered g hg
  have hto : g.canonKey ∈ certKeyTree.toList := KeyTree.mem_implies_mem_toList certKeyTree g.canonKey hmem
  have hcontains := List.all_eq_true.mp certKeyTree_subset g.canonKey hto
  obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp hcontains
  have heq' : g.canonKey = y := Nat.beq_eq.mp heq
  obtain ⟨e, he, hek⟩ := List.mem_map.mp hy
  refine ⟨e.2, ?_⟩
  rw [heq', ← hek]
  exact checkEntry_sound e (List.all_eq_true.mp allCertEntries_ok e he)


/-! ## 6. Public Theorem `lower_twelve` -/

private theorem twelve_points_contradiction {x y : Fin 12 → ℝ}
    (hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15)
    (hp : ∀ i j, i ≠ j → 34 < (x j - x i) ^ 2 + (y j - y i) ^ 2) : False := by
  obtain ⟨g, hg, hg_range, hreal⟩ := extract_valid_grid x y hw hp
  obtain ⟨l, hcheck⟩ := all_valid_grids_certified g hg
  obtain ⟨s, _, hs⟩ := exists_sym_key_eq_canonKey g
  rw [hs, decodeKey_key (g.sym s) (Grid.sym_inRange hg_range s)] at hcheck
  have htot : cellCnt g.c00 + cellCnt g.c10 + cellCnt g.c20 +
      cellCnt g.c01 + cellCnt g.c11 + cellCnt g.c21 +
      cellCnt g.c02 + cellCnt g.c12 + cellCnt g.c22 = 12 := by
    dsimp [validGrid] at hg
    simp only [Bool.and_eq_true, Nat.beq_eq] at hg
    exact hg.1.1.1.2
  have hreal' := realizesGrid_sym hg_range htot s hreal
  rcases hreal' with ⟨e, he⟩
  have hw' := symCoords_walls s hw
  have hp' := symCoords_pairs s hp
  exact checkStream_sound 5000 hcheck
    (fun i => hw' (e i)) (fun i j hij => hp' (e i) (e j) (e.injective.ne hij)) he

public section

namespace LeapsInBounds.Proofs.CircleInSquare12

/-- `s(12) ≥ 2 + 15√34 / 17`. -/
theorem lower_twelve : RadicalLowerBound 12 [(34, 1), (15, 34)] 17 := by
  have hrad : radical [(34, 1), (15, 34)] 17 = 2 + 15 * Real.sqrt 34 / 17 := by
    unfold radical
    norm_num
    ring
  rw [RadicalLowerBound, hrad]
  intro s c hc
  by_contra! hs
  set L : ℝ := s - 2
  have hb := fun i => center_bounds (hc.2.1 i)
  have hL0 : 0 ≤ L := by
    have h0 := hb 0
    dsimp [L]
    linarith
  rcases hL0.eq_or_lt with hLzero | hLpos
  · have h4 := four_le_dist_sq hc (i := 0) (j := 1) (by decide)
    have h0 := hb 0
    have h1 := hb 1
    have hs2 : s = 2 := by linarith
    rw [hs2] at h0 h1
    nlinarith only [h0, h1, h4]
  · have h34 : Real.sqrt 34 ^ 2 = 34 := Real.sq_sqrt (by norm_num)
    have hLlt : L < 15 * Real.sqrt 34 / 17 := by dsimp [L]; linarith
    have h17L2 : 17 * L ^ 2 < 450 := by
      have hmul : 17 * L < 15 * Real.sqrt 34 := by linarith
      have hsq : (17 * L) ^ 2 < (15 * Real.sqrt 34) ^ 2 := by
        nlinarith only [mul_pos (show 0 < 15 * Real.sqrt 34 - 17 * L by linarith)
                                (show 0 < 15 * Real.sqrt 34 + 17 * L by linarith)]
      have hrhs : (15 * Real.sqrt 34) ^ 2 = 17 * 450 := by
        calc
          (15 * Real.sqrt 34) ^ 2 = 225 * Real.sqrt 34 ^ 2 := by ring
          _ = 17 * 450 := by rw [h34]; ring
      nlinarith only [hsq, hrhs]
    let x : Fin 12 → ℝ := fun i => 15 * (c i 0 - 1) / L
    let y : Fin 12 → ℝ := fun i => 15 * (c i 1 - 1) / L
    have hw : ∀ i, 0 ≤ x i ∧ x i ≤ 15 ∧ 0 ≤ y i ∧ y i ≤ 15 := by
      intro i
      obtain ⟨hx0, hx1, hy0, hy1⟩ := hb i
      dsimp [x, y]
      refine ⟨div_nonneg (by linarith) hLpos.le, (div_le_iff₀ hLpos).mpr ?_,
              div_nonneg (by linarith) hLpos.le, (div_le_iff₀ hLpos).mpr ?_⟩ <;>
        · dsimp [L] at *
          nlinarith
    have hsep : ∀ i j, i ≠ j → 34 < (x j - x i) ^ 2 + (y j - y i) ^ 2 := by
      intro i j hij
      have h4 := four_le_dist_sq hc hij
      have hscale : ((x j - x i) ^ 2 + (y j - y i) ^ 2) * L ^ 2 =
          225 * ((c j 0 - c i 0) ^ 2 + (c j 1 - c i 1) ^ 2) := by
        dsimp [x, y]
        field_simp [ne_of_gt hLpos]
        ring
      have hL2 : 0 < L ^ 2 := sq_pos_of_pos hLpos
      nlinarith only [h4, hscale, h17L2, hL2]
    exact twelve_points_contradiction hw hsep

end LeapsInBounds.Proofs.CircleInSquare12
