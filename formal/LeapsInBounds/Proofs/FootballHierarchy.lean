module

public import LeapsInBounds.Proofs.FootballAdjacency
public import Mathlib.Algebra.BigOperators.Fin

public section

namespace LeapsInBounds.Proofs.TernaryPoolSearch

private def kids (x : ℕ) : List ℕ := [3*x, 3*x+1, 3*x+2]
private def down (g : ℕ → ℕ) (x : ℕ) : ℕ := g (3*x) + g (3*x+1) + g (3*x+2)

-- Count all horizontal neighbors and both copies of the sibling edges.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem adj_children_table : ∀ m : Fin 4, ∀ x : Fin (3^m.val),
    ((adj (m.val+1) (3*x.val)) ++ (adj (m.val+1) (3*x.val+1)) ++
      (adj (m.val+1) (3*x.val+2))).Perm
    (kids x.val ++ kids x.val ++ (adj m.val x.val).flatMap kids) := by decide +kernel

private theorem sum_kids (g : ℕ → ℕ) (l : List ℕ) :
    ((l.flatMap kids).map g).sum = (l.map (down g)).sum := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    simp [List.flatMap_cons, ih, kids, down, Nat.add_assoc]

private theorem sum_neighbors (g : ℕ → ℕ) (m x : ℕ) (hm : m<4) (hx : x<3^m) :
    ((adj (m+1) (3*x)).map g).sum + ((adj (m+1) (3*x+1)).map g).sum +
      ((adj (m+1) (3*x+2)).map g).sum =
    2 * down g x + ((adj m x).map (down g)).sum := by
  have eq := ((adj_children_table ⟨m,hm⟩ ⟨x,hx⟩).map g).sum_eq
  simp only [List.map_append, List.sum_append, sum_kids] at eq
  simpa [kids, down, two_mul, Nat.add_assoc] using eq

private theorem covers_down (g : ℕ → ℕ) (m : ℕ) (hm : m < 4)
    (hc : ∀ y<3^(m+1), 3^(5-(m+1)) ≤ (11-2*(m+1))*g y +
      ((adj (m+1) y).map g).sum) (x : ℕ) (hx : x<3^m) :
    3^(5-m) ≤ (11-2*m)*down g x + ((adj m x).map (down g)).sum := by
  have p : 3^(m+1) = 3^m*3 := pow_succ _ _
  have h₀ := hc (3*x) (by omega)
  have h₁ := hc (3*x+1) (by omega)
  have h₂ := hc (3*x+2) (by omega)
  have h := sum_neighbors g m x hm hx
  have pow : 3^(5-m) = 3^(5-(m+1)) * 3 := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  have coef : 11-2*m=(11-2*(m+1))+2 := by omega
  rw [pow, coef, Nat.add_mul, Nat.add_assoc, ← h]
  unfold down
  simp only [Nat.mul_add] at h₀ h₁ h₂ ⊢
  omega

private def levels (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => g
  | n+1 => down (levels g n)

private def descendants : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | n+1, x => descendants n (3*x) ++ descendants n (3*x+1) ++ descendants n (3*x+2)

private theorem sum_levels (g : ℕ → ℕ) (n x : ℕ) :
    levels g n x = ((descendants n x).map g).sum := by
  induction n generalizing x with
  | zero => simp [levels, descendants]
  | succ n ih =>
    simp only [levels, down, ih, descendants, List.map_append, List.sum_append]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Projecting the four-letter fiber counts recovers every prefix constraint. -/
theorem hierarchy (f : Fin 81 → ℕ) (hsize : ∑ i, f i = 26)
    (hcap : ∀ i, f i ≤ 3)
    (hcov : ∀ x : Fin 81, 3 ≤ 3*f x +
      ((adj 4 x.val).map (fun y => f ⟨y%81, Nat.mod_lt _ (by decide)⟩)).sum) :
    ∃ q : ℕ → ℕ → ℕ, q 0 0 = 26 ∧
      (∀ m < 4, ∀ x < 3^m, q m x = q (m+1) (3*x) + q (m+1) (3*x+1) + q (m+1) (3*x+2)) ∧
      (∀ m ≤ 4, ∀ x < 3^m, q m x ≤ 3^(5-m)) ∧
      (∀ m ≤ 4, ∀ x < 3^m, 3^(5-m) ≤ (11-2*m)*q m x+((adj m x).map (q m)).sum) := by
  let g : ℕ → ℕ := fun y => f ⟨y%81, Nat.mod_lt _ (by decide)⟩
  let q : ℕ → ℕ → ℕ := fun m => levels g (4-m)
  have hs (m : ℕ) (hm : m<4) : q m = down (q (m+1)) := by
    dsimp only [q]
    rw [show 4-m = (4-(m+1))+1 by omega]
    rfl
  refine ⟨q, ?_, fun m hm x _ => congrFun (hs m hm) x, ?_, ?_⟩
  · change levels g 4 0 = 26
    rw [sum_levels, show descendants 4 0 = List.ofFn (fun i : Fin 81 => i.val) by decide +kernel,
      List.map_ofFn, List.sum_ofFn]
    simpa [Function.comp_def, g, Nat.mod_eq_of_lt] using hsize
  · intro m hm
    induction hm using Nat.decreasingInduction with
    | self => intro x _; exact hcap _
    | of_succ m h ih =>
      intro x hx
      rw [hs m h]
      unfold down
      have p : 3^(m+1) = 3^m*3 := pow_succ _ _
      have h₀ := ih (3*x) (by omega)
      have h₁ := ih (3*x+1) (by omega)
      have h₂ := ih (3*x+2) (by omega)
      rw [show 5-m = (5-(m+1))+1 by omega, pow_succ]
      omega
  · intro m hm
    induction hm using Nat.decreasingInduction with
    | self =>
      intro x hx
      have h := hcov ⟨x,hx⟩
      have hx' : x < 81 := hx
      simpa [q, levels, g, Nat.mod_eq_of_lt hx'] using h
    | of_succ m h ih => simpa only [hs m h] using covers_down (q (m+1)) m h ih

end LeapsInBounds.Proofs.TernaryPoolSearch
