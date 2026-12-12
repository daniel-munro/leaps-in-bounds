module

public import LeapsInBounds.Proofs.C16.Boxes

@[expose] public section
namespace LeapsInBounds.Proofs.C16

noncomputable def axis (p : ℕ → Point) (i : ℕ) (v : Bool) : ℝ :=
  if v then (p i).2 else (p i).1

def Lo (p : ℕ → Point) (i : ℕ) (v : Bool) (k : ℤ) := (k : ℝ) ≤ axis p i v
def Hi (p : ℕ → Point) (i : ℕ) (v : Bool) (k : ℤ) := axis p i v ≤ (k : ℝ)
def Gap (p : ℕ → Point) (i j : ℕ) (v : Bool) (k : ℤ) :=
  (k : ℝ) < axis p i v - axis p j v


variable {p : ℕ → Point} {s : Finset ℕ} {i j : ℕ} {v : Bool} {k a b : ℤ}

theorem initBox (h : Valid p s) (i : ℕ) (hi : i ∈ s) :
    (Lo p i false (left i) ∧ Hi p i false (right i)) ∧
    (Lo p i true (bottom i) ∧ Hi p i true (↑(bottom i + 600 : ℕ))) := by
  obtain ⟨hl,hr,hb,ht⟩ := h.1 i hi
  simpa only [Lo,Hi,axis,Bool.false_eq_true,ite_true,ite_false,Int.cast_natCast] using
    And.intro (And.intro hl hr) (And.intro hb ht)

theorem gap_of_bounds (h : Valid p s) (i j : ℕ) (v : Bool) (k : ℤ)
    {a b c d : ℤ} (rev : axis p j v - axis p i v ≤ k)
    (xi : Hi p i (!v) a) (xj : Lo p j (!v) b)
    (yj : Hi p j (!v) c) (yi : Lo p i (!v) d)
    (check : i ∈ s ∧ j ∈ s ∧ i ≠ j ∧ 0 ≤ k ∧ k^2 + (max (a-b) (c-d))^2 ≤ 1000000) :
    Gap p i j v k := by
  obtain ⟨hi,hj,ij,_,rad⟩ := check
  let bound : ℤ := max (a-b) (c-d)
  have abZ : a - b ≤ bound := le_max_left _ _
  have cdZ : c - d ≤ bound := le_max_right _ _
  change k^2 + bound^2 ≤ 1000000 at rad
  have ab : (a : ℝ) - b ≤ (bound : ℝ) := by
    exact_mod_cast abZ
  have cd : (c : ℝ) - d ≤ (bound : ℝ) := by
    exact_mod_cast cdZ
  have radius : (k : ℝ)^2 + (bound : ℝ)^2 ≤ 1000000 := by exact_mod_cast rad
  unfold Hi at xi yj
  unfold Lo at xj yi
  have across : (axis p i (!v) - axis p j (!v))^2 ≤ (bound : ℝ)^2 :=
    sq_le_sq' (by linarith only [yj,yi,cd]) (by linarith only [xi,xj,ab])
  unfold Gap
  by_contra! forward
  have along : (axis p i v - axis p j v)^2 ≤ (k : ℝ)^2 :=
    sq_le_sq' (by linarith only [rev]) forward
  have far := h.2 i hi j hj ij
  unfold Far at far
  have scaled : 1000000 <
      (axis p i v - axis p j v)^2 + (axis p i (!v) - axis p j (!v))^2 := by
    cases v
    · exact far
    · rw [add_comm]
      exact far
  linarith only [scaled,along,across,radius]

theorem gap_step (h : Valid p s) (i j : ℕ) (v : Bool) (k : ℤ)
    {l r a b c d : ℤ} (li : Lo p i v l) (rj : Hi p j v r)
    (xi : Hi p i (!v) a) (xj : Lo p j (!v) b)
    (yj : Hi p j (!v) c) (yi : Lo p i (!v) d)
    (check : r-l ≤ k ∧ i ∈ s ∧ j ∈ s ∧ i ≠ j ∧ 0 ≤ k ∧ k^2 + (max (a-b) (c-d))^2 ≤ 1000000) :
    Gap p i j v k := by
  refine gap_of_bounds h i j v k ?_ xi xj yj yi check.2
  have diff : (r : ℝ) - l ≤ (k : ℝ) := by exact_mod_cast check.1
  unfold Lo at li
  unfold Hi at rj
  linarith only [diff,li,rj]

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

theorem branch (p : ℕ → Point) (i : ℕ) (v : Bool) (k : ℤ)
    (left : Hi p i v k → False) (right : Lo p i v k → False) : False :=
  (le_total (axis p i v) (k : ℝ)).elim left right

end LeapsInBounds.Proofs.C16
