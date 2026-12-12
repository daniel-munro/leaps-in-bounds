module

public import LeapsInBounds.Proofs.C7.Step

/-!
# Bounds for a finite separation proof

One unit is 10,000 ticks. Every step uses an upper bound on the gap
along one axis to force a gap along the other. The integer comparisons
in these applications are all closed by kernel reduction.
-/

@[expose] public section
namespace LeapsInBounds.Proofs.C7

variable {p : Fin 7 → Point} {i j : Fin 7} {v : Bool} {k a b : ℤ}

theorem sizeL : 37320 ≤ L * 10000 ∧ L * 10000 ≤ 37321 := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have nn := Real.sqrt_nonneg 3
  have lo : (1.732 : ℝ) ≤ Real.sqrt 3 := by nlinarith
  have hi : Real.sqrt 3 ≤ (1.7321 : ℝ) := by nlinarith
  unfold L
  constructor <;> linarith

def baseLo (high : Bool) : ℤ := if high then 18660 else 0
def baseHi (high : Bool) : ℤ := if high then 37321 else 18661

theorem initial {u w : Bool} (h : InQuarter u w (p i)) :
    (Lo p i false (baseLo u) ∧ Hi p i false (baseHi u)) ∧
    (Lo p i true (baseLo w) ∧ Hi p i true (baseHi w)) := by
  have both (k : Bool) (x : ℝ) (hc : InHalf k x) :
      (baseLo k : ℝ) ≤ x * 10000 ∧ x * 10000 ≤ (baseHi k : ℝ) := by
    obtain ⟨hl,hu⟩ := sizeL
    cases k <;> norm_num [InHalf,baseLo,baseHi] at hc ⊢ <;> constructor <;> linarith
  exact ⟨both u _ h.1, both w _ h.2⟩

theorem startGap (h : Pattern p) (i j : Fin 7) (v : Bool)
    {a b c d : ℤ} (rev : axis p j v ≤ axis p i v)
    (xi : Hi p i (!v) a) (xj : Lo p j (!v) b) (yj : Hi p j (!v) c) (yi : Lo p i (!v) d)
    (check : i ≠ j ∧ (7194:ℤ)^2 + (max (a-b) (c-d))^2 ≤ 400000000) :
    Gap p i j v 7194 := by
  exact gap_of_bounds h i j v 7194 (by norm_num; linarith) xi xj yj yi
    ⟨check.1,by decide,check.2⟩

theorem gapLo (g : Gap p i j v k) (lo : Lo p j v a) : Lo p i v (a+k) := by
  unfold Gap at g
  unfold Lo at *
  rw [Int.cast_add]
  linarith

theorem gapHi (g : Gap p i j v k) (hi : Hi p i v b) : Hi p j v (b-k) := by
  unfold Gap at g
  unfold Hi at *
  rw [Int.cast_sub]
  linarith

theorem clash (g : Gap p i j v k) (hi : Hi p i v b) (lo : Lo p j v a)
    (h : b - a ≤ k) : False := by
  have h' : (b:ℝ) - a ≤ k := by exact_mod_cast h
  unfold Gap at g
  unfold Lo at lo
  unfold Hi at hi
  linarith

theorem branch (p : Fin 7 → Point) (i : Fin 7) (v : Bool) (k : ℤ)
    (left : Hi p i v k → False) (right : Lo p i v k → False) : False :=
  (le_total (axis p i v) (k : ℝ)).elim left right

def closeBound (t : ℝ) (l u : ℤ) := (u : ℝ) ≤ 10000*t + 100 ∧ 10000*t - 100 ≤ (l:ℝ)

theorem closePoint {l r b t : ℤ} {x y : ℝ} (xl : Lo p i false l) (xr : Hi p i false r)
    (yb : Lo p i true b) (yt : Hi p i true t)
    (hx : closeBound x l r) (hy : closeBound y b t) : Close (p i) (x,y) := by
  simp only [Lo,Hi,axis,Bool.false_eq_true,ite_false,ite_true] at xl xr yb yt
  unfold closeBound at hx hy
  simp only [Close,abs_le]
  exact ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩

theorem boundL {l u : ℤ} (h : 37221 ≤ l ∧ u ≤ 37420) : closeBound L l u := by
  have lo : (37221 : ℝ) ≤ l := by exact_mod_cast h.1
  have hi : (u : ℝ) ≤ 37420 := by exact_mod_cast h.2
  obtain ⟨x,y⟩ := sizeL
  constructor <;> linarith

theorem boundZero {l u : ℤ} (h : -100 ≤ l ∧ u ≤ 100) : closeBound 0 l u := by
  unfold closeBound
  norm_num
  exact ⟨by exact_mod_cast h.2,by exact_mod_cast h.1⟩

theorem boundOne {l u : ℤ} (h : 9900 ≤ l ∧ u ≤ 10100) : closeBound 1 l u := by
  unfold closeBound
  norm_num
  exact ⟨by exact_mod_cast h.2,by exact_mod_cast h.1⟩

theorem boundTwo {l u : ℤ} (h : 19900 ≤ l ∧ u ≤ 20100) : closeBound 2 l u := by
  unfold closeBound
  norm_num
  exact ⟨by exact_mod_cast h.2,by exact_mod_cast h.1⟩

end LeapsInBounds.Proofs.C7
