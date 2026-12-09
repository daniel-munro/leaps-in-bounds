module

public import LeapsInBounds.Proofs.BookRamseyGen.LayerA
public import LeapsInBounds.Proofs.BookRamseyWeighted

/-!
# Book Ramsey cells: soundness of the weighted triangle count (layer A)

Matrix side (`LeapsInBounds.Proofs.BookRamseyWeighted`): every red triangle has degree sum at most `N + 2r + 1`
(`tri_deg_le`, from `common_red_clique`), and for weights `W ≥ 0` with `w0 ≤ W i + W j + W l` on every red
triangle, `w0 T ≤ 3 r ∑ W i d_i` (`weighted_sum_gen`); with `triangle_lower` this bounds the budget.

List side: `minTri` is at most the weight of every admissible triple (`minTri_le`), where the admissible triples
are the three-element sublists of the degree list with multiplicities (`expand`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
open scoped List

/-! ## Matrix side -/

section Matrix
variable {N : ℕ} {r b : ℤ} {A : Fin N → Fin N → ℤ}

/-- Every red triangle has degree sum at most `N + 2r + 1`. -/
theorem tri_deg_le (h : Avoiding r b A) (hc : 3 * (b + 5 * r) ≤ 2 * ((N : ℤ) + 2 * r + 1))
    {i j l : Fin N} (hij : A i j = 1) (hjl : A j l = 1) (hli : A l i = 1) :
    deg A i + deg A j + deg A l ≤ (N : ℤ) + 2 * r + 1 := by
  have hji : A j i = 1 := (h.symm j i).trans hij
  have hlj : A l j = 1 := (h.symm l j).trans hjl
  have hil : A i l = 1 := (h.symm i l).trans hli
  by_cases h1 : b + 5 * r < deg A i + deg A j
  · have := (common_red_clique h hij h1).2 l hil hjl
    omega
  by_cases h2 : b + 5 * r < deg A j + deg A l
  · have := (common_red_clique h hjl h2).2 i hji hli
    omega
  by_cases h3 : b + 5 * r < deg A l + deg A i
  · have := (common_red_clique h hli h3).2 j hlj hij
    omega
  omega

/-- The weighted count of ordered red triangles, for arbitrary non-negative vertex weights. -/
theorem weighted_sum_gen (h : Avoiding r b A) (W : Fin N → ℤ) (hW : ∀ i, 0 ≤ W i) (w0 : ℤ)
    (hw : ∀ i j l, A i j = 1 → A j l = 1 → A l i = 1 → w0 ≤ W i + W j + W l) :
    w0 * tripleSum (tri A) ≤ 3 * (∑ i, W i * (r * deg A i)) := by
  let f : Fin N → Fin N → Fin N → ℤ := fun i j l => W i * tri A i j l
  let g : Fin N → Fin N → Fin N → ℤ := fun i j l => W j * tri A i j l
  let t : Fin N → Fin N → Fin N → ℤ := fun i j l => W l * tri A i j l
  have eqg : tripleSum g = tripleSum f := by
    refine (congrArg tripleSum (show g = (fun i j l => f j i l) from ?_)).trans
      (triple_first_second f)
    funext i j l
    dsimp [g, f]
    rw [tri_swap h i j l]
  have eqt : tripleSum t = tripleSum g := by
    refine (congrArg tripleSum (show t = (fun i j l => g i l j) from ?_)).trans
      (triple_second_third g)
    funext i j l
    dsimp [g, t]
    rw [tri_last h i j l]
  have point (i j l : Fin N) : w0 * tri A i j l ≤ f i j l + g i j l + t i j l := by
    dsimp [f, g, t, tri]
    rcases h.binary i j with ha | ha <;> rcases h.binary j l with hb | hb <;>
      rcases h.binary l i with hc | hc <;> simp [ha, hb, hc]
    exact hw i j l ha hb hc
  have combined : w0 * tripleSum (tri A) ≤ tripleSum f + tripleSum g + tripleSum t := by
    simp only [tripleSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      Finset.sum_le_sum (fun l _ => point i j l)))
  have wu (i : Fin N) : W i * (∑ j, ∑ l, tri A i j l) ≤ W i * (r * deg A i) := by
    have d : (∑ j, ∑ l, tri A i j l) ≤ r * deg A i := by
      unfold deg
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [tri_row h]
      rcases h.binary i j with he | he
      · simp [he]
      · simpa [he] using h.red_cap i j he
    exact mul_le_mul_of_nonneg_left d (hW i)
  have upper : tripleSum f ≤ ∑ i, W i * (r * deg A i) := by
    unfold tripleSum
    dsimp [f]
    simp only [← Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => wu i)
  rw [eqt, eqg] at combined
  linarith

/-- Without red triangles the triangle count is zero. -/
theorem tripleSum_zero (h : Avoiding r b A)
    (hno : ∀ i j l, A i j = 1 → A j l = 1 → A l i = 1 → False) : tripleSum (tri A) = 0 := by
  unfold tripleSum
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun l _ => ?_)))
  unfold tri
  rcases h.binary i j with ha | ha <;> rcases h.binary j l with hb | hb <;>
    rcases h.binary l i with hc | hc <;> simp [ha, hb, hc]
  exact hno i j l ha hb hc

end Matrix

/-! ## List side -/

/-- The degrees of a present list with their multiplicities. -/
def expand (p : List (ℕ × ℕ)) : List ℕ := p.flatMap (fun x => List.replicate x.2 x.1)

theorem expand_cons (x : ℕ × ℕ) (p : List (ℕ × ℕ)) : expand (x :: p) = List.replicate x.2 x.1 ++ expand p := rfl

theorem mem_expand {p : List (ℕ × ℕ)} {c : ℕ} (h : c ∈ expand p) : ∃ y ∈ p, y.1 = c := by
  simp only [expand, List.mem_flatMap, List.mem_replicate] at h
  obtain ⟨y, hy, _, rfl⟩ := h
  exact ⟨y, hy, rfl⟩

theorem foldl_min_le (g : ℕ × ℕ → ℕ) (c : ℕ × ℕ → Bool) :
    ∀ (l : List (ℕ × ℕ)) (a : ℕ),
      l.foldl (fun acc y => if c y then min acc (g y) else acc) a ≤ a ∧
      ∀ y ∈ l, c y = true → l.foldl (fun acc y => if c y then min acc (g y) else acc) a ≤ g y
  | [], a => ⟨le_rfl, fun y hy => by simp at hy⟩
  | x :: l, a => by
    obtain ⟨h1, h2⟩ := foldl_min_le g c l (if c x then min a (g x) else a)
    simp only [List.foldl_cons]
    refine ⟨le_trans h1 (by split_ifs <;> simp), ?_⟩
    intro y hy hc
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_trans h1 (by rw [ite_eq_left hc]; exact min_le_right _ _)
    · exact h2 y hy hc

theorem minPair_le (w : ℕ → ℕ) (L : ℕ) :
    ∀ (p : List (ℕ × ℕ)) (a c : ℕ), [a, c] <+ expand p → a + c ≤ L → minPair w L p ≤ w a + w c
  | [], a, c, hs, _ => by simp [expand] at hs
  | x :: p, a, c, hs, hL => by
    rw [expand_cons, List.sublist_append_iff] at hs
    obtain ⟨l1, l2, e, s1, s2⟩ := hs
    obtain ⟨j, hj, rfl⟩ := List.sublist_replicate_iff.mp s1
    simp only [minPair]
    match j, hj, e with
    | 0, _, e =>
      simp only [List.replicate_zero, List.nil_append] at e
      subst e
      exact le_trans (min_le_right _ _) (minPair_le w L p a c s2 hL)
    | 1, _, e =>
      simp only [List.replicate_one, List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨y, hy, rfl⟩ := mem_expand (List.singleton_sublist.mp s2)
      refine le_trans (min_le_left _ _) ?_
      exact (foldl_min_le (fun y => w x.1 + w y.1) (fun y => Nat.ble (x.1 + y.1) L) p _).2 y hy
        (Nat.ble_eq_true_of_le hL)
    | 2, hj, e =>
      simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      refine le_trans (min_le_left _ _) (le_trans (foldl_min_le _ _ p _).1 ?_)
      rw [ite_eq_left (by simp only [Bool.and_eq_true]; exact ⟨Nat.ble_eq_true_of_le hj, Nat.ble_eq_true_of_le (by omega)⟩)]
      omega
    | j + 3, _, e =>
      have := congrArg List.length e
      simp at this
      omega

theorem minTri_le (w : ℕ → ℕ) (L : ℕ) :
    ∀ (p : List (ℕ × ℕ)) (a c d : ℕ), [a, c, d] <+ expand p → a + c + d ≤ L →
      minTri w L p ≤ w a + w c + w d
  | [], a, c, d, hs, _ => by simp [expand] at hs
  | x :: p, a, c, d, hs, hL => by
    rw [expand_cons, List.sublist_append_iff] at hs
    obtain ⟨l1, l2, e, s1, s2⟩ := hs
    obtain ⟨j, hj, rfl⟩ := List.sublist_replicate_iff.mp s1
    simp only [minTri]
    match j, hj, e with
    | 0, _, e =>
      simp only [List.replicate_zero, List.nil_append] at e
      subst e
      exact le_trans (min_le_right _ _) (minTri_le w L p a c d s2 hL)
    | 1, _, e =>
      simp only [List.replicate_one, List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine le_trans (min_le_left _ _) (le_trans (min_le_right _ _) ?_)
      rw [ite_eq_left (Nat.ble_eq_true_of_le (by omega))]
      have := minPair_le w (L - x.1) p c d s2 (by omega)
      omega
    | 2, hj, e =>
      simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨y, hy, rfl⟩ := mem_expand (List.singleton_sublist.mp s2)
      refine le_trans (min_le_left _ _) (le_trans (min_le_left _ _) ?_)
      rw [ite_eq_left (Nat.ble_eq_true_of_le hj)]
      refine le_trans ((foldl_min_le (fun y => 2 * w x.1 + w y.1) (fun y => Nat.ble (2 * x.1 + y.1) L) p _).2 y hy
        (Nat.ble_eq_true_of_le (by omega))) ?_
      show 2 * w x.1 + w y.1 ≤ w x.1 + w x.1 + w y.1
      omega
    | 3, hj, e =>
      simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      refine le_trans (min_le_left _ _) (le_trans (min_le_left _ _) ?_)
      rw [ite_eq_left (Nat.ble_eq_true_of_le (by omega))]
      refine le_trans (foldl_min_le _ _ p _).1 ?_
      rw [ite_eq_left (by simp only [Bool.and_eq_true]; exact ⟨Nat.ble_eq_true_of_le hj, Nat.ble_eq_true_of_le (by omega)⟩)]
      omega
    | j + 4, _, e =>
      have := congrArg List.length e
      simp at this
      omega

end LeapsInBounds.Proofs.BookRamseyGen
