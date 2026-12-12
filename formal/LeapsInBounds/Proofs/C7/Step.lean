module

public import LeapsInBounds.Proofs.C7.Bounds

@[expose] public section
namespace LeapsInBounds.Proofs.C7

variable {p : Fin 7 → Point}

theorem gap_of_bounds (h : Pattern p) (i j : Fin 7) (v : Bool) (k : ℤ)
    {a b c d : ℤ} (rev : axis p j v - axis p i v ≤ k)
    (xi : Hi p i (!v) a) (xj : Lo p j (!v) b)
    (yj : Hi p j (!v) c) (yi : Lo p i (!v) d)
    (check : i ≠ j ∧ 0 ≤ k ∧ k^2 + (max (a-b) (c-d))^2 ≤ 400000000) :
    Gap p i j v k := by
  obtain ⟨ij,_,rad⟩ := check
  let bound : ℤ := max (a-b) (c-d)
  have abZ : a - b ≤ bound := le_max_left _ _
  have cdZ : c - d ≤ bound := le_max_right _ _
  change k^2 + bound^2 ≤ 400000000 at rad
  have ab : (a : ℝ) - b ≤ (bound : ℝ) := by
    exact_mod_cast abZ
  have cd : (c : ℝ) - d ≤ (bound : ℝ) := by
    exact_mod_cast cdZ
  have radius : (k : ℝ)^2 + (bound : ℝ)^2 ≤ 400000000 := by exact_mod_cast rad
  unfold Hi at xi yj
  unfold Lo at xj yi
  have across : (axis p i (!v) - axis p j (!v))^2 ≤ (bound : ℝ)^2 :=
    sq_le_sq' (by linarith only [yj,yi,cd]) (by linarith only [xi,xj,ab])
  unfold Gap
  by_contra! forward
  have along : (axis p i v - axis p j v)^2 ≤ (k : ℝ)^2 :=
    sq_le_sq' (by linarith only [rev]) forward
  have far := h.far i j ij
  unfold Far at far
  have scaled : 400000000 <
      (axis p i v - axis p j v)^2 + (axis p i (!v) - axis p j (!v))^2 := by
    calc
      400000000 < 100000000 * (((p i).1-(p j).1)^2 + ((p i).2-(p j).2)^2) := by
        linarith only [far]
      _ = _ := by cases v <;> simp [axis] <;> ring
  linarith only [scaled,along,across,radius]

theorem gap_step (h : Pattern p) (i j : Fin 7) (v : Bool) (k : ℤ)
    {l r a b c d : ℤ} (li : Lo p i v l) (rj : Hi p j v r)
    (xi : Hi p i (!v) a) (xj : Lo p j (!v) b)
    (yj : Hi p j (!v) c) (yi : Lo p i (!v) d)
    (check : r-l ≤ k ∧ i ≠ j ∧ 0 ≤ k ∧ k^2 + (max (a-b) (c-d))^2 ≤ 400000000) :
    Gap p i j v k := by
  refine gap_of_bounds h i j v k ?_ xi xj yj yi check.2
  have diff : (r : ℝ) - l ≤ (k : ℝ) := by exact_mod_cast check.1
  unfold Lo at li
  unfold Hi at rj
  linarith only [diff,li,rj]

end LeapsInBounds.Proofs.C7
