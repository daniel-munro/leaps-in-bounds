module

public import LeapsInBounds.Proofs.C16.Boxes

namespace LeapsInBounds.Proofs.C16

open Finset

private theorem covered {a : Point} (h : Inside a) : ∃ i : Fin 20, Box i.val a := by
  obtain ⟨x₀,x₁,y₀,y₁⟩ := h
  have col : ∃ c : Fin 4, (left c.val : ℝ) ≤ a.1 ∧ a.1 ≤ (right c.val : ℝ) := by
    by_cases h₁ : a.1 ≤ 700
    · exact ⟨0,by norm_num [left]; exact x₀,by norm_num [right]; exact h₁⟩
    by_cases h₂ : a.1 ≤ 1500
    · exact ⟨1,by norm_num [left]; linarith,by norm_num [right]; exact h₂⟩
    by_cases h₃ : a.1 ≤ 2300
    · exact ⟨2,by norm_num [left]; linarith,by norm_num [right]; exact h₃⟩
    exact ⟨3,by norm_num [left]; linarith,by norm_num [right]; exact x₁⟩
  have row : ∃ r : Fin 5, ((600*r.val : ℕ) : ℝ) ≤ a.2 ∧
      a.2 ≤ ((600*r.val+600 : ℕ) : ℝ) := by
    by_cases h₁ : a.2 ≤ 600
    · exact ⟨0,by norm_num; exact y₀,by norm_num; exact h₁⟩
    by_cases h₂ : a.2 ≤ 1200
    · exact ⟨1,by norm_num; linarith,by norm_num; exact h₂⟩
    by_cases h₃ : a.2 ≤ 1800
    · exact ⟨2,by norm_num; linarith,by norm_num; exact h₃⟩
    by_cases h₄ : a.2 ≤ 2400
    · exact ⟨3,by norm_num; linarith,by norm_num; exact h₄⟩
    exact ⟨4,by norm_num; linarith,by norm_num; exact y₁⟩
  obtain ⟨c,cl,cr⟩ := col
  obtain ⟨r,rb,rt⟩ := row
  let k := 4*r.val+c.val
  have ck := c.isLt
  have rk := r.isLt
  have hk : k < 20 := by dsimp [k]; omega
  have mod : k % 4 = c.val := by dsimp [k]; omega
  have div : k / 4 = r.val := by dsimp [k]; omega
  have le : left k = left c.val := by simp only [left,mod,Nat.mod_eq_of_lt ck]
  have ri : right k = right c.val := by simp only [right,mod,Nat.mod_eq_of_lt ck]
  have bo : bottom k = 600*r.val := by simp only [bottom,div]
  refine ⟨⟨k,hk⟩,?_⟩
  change Box k a
  rw [Box,le,ri,bo]
  exact ⟨cl,cr,rb,rt⟩

private theorem cell_diameter {i : ℕ} {a b : Point} (ha : Box i a) (hb : Box i b) :
    ¬ Far a b := by
  obtain ⟨al,ar,ab,atop⟩ := ha
  obtain ⟨bl,br,bb,btop⟩ := hb
  have width : (right i : ℝ) - (left i : ℝ) ≤ 800 := by
    unfold left right
    split_ifs <;> norm_num
  simp only [Nat.cast_add,Nat.cast_ofNat] at atop btop
  have wx := mul_nonneg (show 0 ≤ 800+(a.1-b.1) by linarith only [al,br,width])
    (show 0 ≤ 800-(a.1-b.1) by linarith only [ar,bl,width])
  have wy := mul_nonneg (show 0 ≤ 600+(a.2-b.2) by linarith only [ab,btop])
    (show 0 ≤ 600-(a.2-b.2) by linarith only [atop,bb])
  intro far
  unfold Far at far
  nlinarith only [far,wx,wy]

/-- Every separated family occupies sixteen distinct cells of the four-by-five tiling. -/
public theorem cells_exist (q : Fin 16 → Point) (hq : ∀ i, Inside (q i)) (hsep : Separated q) :
    ∃ (s : Finset ℕ) (p : ℕ → Point), s ⊆ Finset.range 20 ∧ s.card = 16 ∧ Valid p s := by
  classical
  let tile (i : Fin 16) := Classical.choose (covered (hq i))
  let f (i : Fin 16) : ℕ := (tile i).val
  have atCell (i : Fin 16) : Box (f i) (q i) := Classical.choose_spec (covered (hq i))
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact cell_diameter (atCell i) (eq.symm ▸ atCell j) (hsep i j ne)
  let p (k : ℕ) := q (Function.invFun f k)
  have recover (i : Fin 16) : p (f i) = q i :=
    congrArg q (Function.leftInverse_invFun inj i)
  refine ⟨univ.image f,p,?_,?_,?_,?_⟩
  · intro k hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (tile i).isLt
  · rw [card_image_of_injective _ inj]
    simp
  · intro k hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    rw [recover]
    exact atCell i
  · intro k hk l hl ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    obtain ⟨j,_,rfl⟩ := mem_image.mp hl
    rw [recover,recover]
    exact hsep i j (fun eq => ne (congrArg f eq))

end LeapsInBounds.Proofs.C16
