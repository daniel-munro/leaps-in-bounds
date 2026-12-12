module

public import LeapsInBounds.Proofs.C16.Common

namespace LeapsInBounds.Proofs.C16

/-- A transverse displacement of at most s leaves a strictly larger forward
step than 1000-s/3. The estimate includes both s=0 and s=600. -/
private theorem step_gap {a b v s : ℝ} (ord : a ≤ b) (lo : 0 ≤ s) (hi : s ≤ 600)
    (span : |v| ≤ s) (apart : 1000000 < (a-b)^2+v^2) : 1000-s/3 < b-a := by
  by_contra! h
  have v₂ := sq_le_sq' (abs_le.mp span).1 (abs_le.mp span).2
  have u₂ : (b-a)^2 ≤ (1000-s/3)^2 := sq_le_sq' (by linarith) h
  have hs := mul_nonneg lo (sub_nonneg.mpr hi)
  nlinarith only [v₂,u₂,apart,hs]

/-- Three forward steps constrain corresponding entries in any two lines
more tightly than the largest transverse span used to bound those steps. -/
private theorem line_spread (X : Fin 4 → Fin 4 → ℝ) (s : ℝ)
    (box : ∀ i j, 0 ≤ X i j ∧ X i j ≤ 3000)
    (gap : ∀ i k j, i < k → 1000-s/3 < X k j-X i j) (i j k : Fin 4) :
    |X i j-X i k| < s := by
  have g₁ := gap 0 1 j (by decide)
  have g₂ := gap 1 2 j (by decide)
  have g₃ := gap 2 3 j (by decide)
  have h₁ := gap 0 1 k (by decide)
  have h₂ := gap 1 2 k (by decide)
  have h₃ := gap 2 3 k (by decide)
  have b₁ := (box 0 j).1
  have b₂ := (box 3 j).2
  have b₃ := (box 0 k).1
  have b₄ := (box 3 k).2
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith

/-- A tiled four-by-four configuration in the 3000-square contains two
points at distance at most 1000. -/
public theorem grid_impossible {p : Grid → Point} (h : Tiled p)
    (hx : ∀ i j : Grid, i.1 < j.1 → (p i).1 ≤ (p j).1)
    (hy : ∀ i j : Grid, i.2 < j.2 → (p i).2 ≤ (p j).2) : False := by
  classical
  obtain ⟨box,sep,col,row⟩ := h
  let X (i j : Fin 4) := (p (i,j)).1
  let Y (i j : Fin 4) := (p (j,i)).2
  let span (t : Fin 4 × Fin 4 × Fin 4) := max
    (|X t.1 t.2.1-X t.1 t.2.2|) (|Y t.1 t.2.1-Y t.1 t.2.2|)
  obtain ⟨t,_,top⟩ := Finset.exists_max_image Finset.univ span Finset.univ_nonempty
  let s := span t
  have wx (i j k : Fin 4) : |X i j-X i k| ≤ s :=
    (le_max_left _ _).trans (top (i,j,k) (by simp))
  have wy (i j k : Fin 4) : |Y i j-Y i k| ≤ s :=
    (le_max_right _ _).trans (top (i,j,k) (by simp))
  have lo : 0 ≤ s := (abs_nonneg _).trans (wx 0 0 0)
  have hi : s ≤ 600 := max_le (col (t.1,t.2.1) (t.1,t.2.2) rfl)
    (row (t.2.1,t.1) (t.2.2,t.1) rfl)
  have gx (i k j : Fin 4) (lt : i < k) : 1000-s/3 < X k j-X i j := by
    have ne : (i,j) ≠ (k,j) := fun e => lt.ne (congrArg Prod.fst e)
    exact step_gap (hx (i,j) (k,j) lt) lo hi (wy j i k) (sep _ _ ne)
  have gy (i k j : Fin 4) (lt : i < k) : 1000-s/3 < Y k j-Y i j := by
    have ne : (j,i) ≠ (j,k) := fun e => lt.ne (congrArg Prod.snd e)
    have hh := sep _ _ ne
    unfold Far at hh
    exact step_gap (hy (j,i) (j,k) lt) lo hi (wx j i k) (by rwa [add_comm])
  have sx := line_spread X s (fun i j => ⟨(box (i,j)).1,(box (i,j)).2.1⟩)
    gx t.1 t.2.1 t.2.2
  have sy := line_spread Y s (fun i j => (box (j,i)).2.2) gy t.1 t.2.1 t.2.2
  exact (lt_irrefl s) (max_lt sx sy)

end LeapsInBounds.Proofs.C16
