module

public import LeapsInBounds.Proofs.BookRamseyGen.TriA

/-!
# Book Ramsey cells: layer A excludes the histograms it accepts

For a graph of the cell whose degrees lie in the window `vals`, the present list of its histogram lists every degree
with its number of vertices, so three vertices of a red triangle give an admissible triple; `closeW` and `closeA`
then contradict the triangle count.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
open scoped List

/-! ## The present list of a histogram -/

section Lists
variable (nd : ℕ → ℕ)

theorem expand_present : ∀ vals : List ℕ,
    expand (present2 vals (vals.map nd)) = vals.flatMap (fun d => List.replicate (nd d) d)
  | [] => rfl
  | d :: vals => by
    simp only [List.map_cons, present2, List.flatMap_cons]
    by_cases h : nd d = 0
    · simp [h, expand_present vals]
    · have hb : Nat.beq (nd d) 0 = false := by
        cases hn : nd d with
        | zero => exact absurd hn h
        | succ n => rfl
      simp only [hb, Bool.false_eq_true, ite_false, expand_cons, expand_present vals]

theorem count_expand (x : ℕ) : ∀ vals : List ℕ, vals.Nodup →
    List.count x (expand (present2 vals (vals.map nd))) = if x ∈ vals then nd x else 0
  | [], _ => by simp [present2, expand]
  | d :: vals, hnd => by
    rw [expand_present] at *
    have ih := count_expand x vals (List.nodup_cons.mp hnd).2
    rw [expand_present] at ih
    simp only [List.flatMap_cons, List.count_append, List.count_replicate, ih, List.mem_cons, beq_iff_eq]
    by_cases hx : d = x
    · subst hx
      simp [(List.nodup_cons.mp hnd).1]
    · have hx' : ¬ x = d := fun e => hx e.symm
      simp [hx, hx']

theorem expand_pairwise : ∀ vals : List ℕ, vals.Pairwise (· < ·) →
    (expand (present2 vals (vals.map nd))).Pairwise (· ≤ ·)
  | [], _ => by simp [present2, expand]
  | d :: vals, hs => by
    rw [expand_present]
    have ih := expand_pairwise vals (List.pairwise_cons.mp hs).2
    rw [expand_present] at ih
    simp only [List.flatMap_cons]
    refine List.pairwise_append.mpr ⟨by simp [List.pairwise_replicate], ih, ?_⟩
    intro a ha c hc
    rw [List.mem_replicate] at ha
    simp only [List.mem_flatMap, List.mem_replicate] at hc
    obtain ⟨y, hy, _, rfl⟩ := hc
    rw [ha.2]
    exact le_of_lt ((List.pairwise_cons.mp hs).1 c hy)

theorem foldl_present (w : ℕ → ℕ) : ∀ (vals : List ℕ) (a : ℕ),
    (present2 vals (vals.map nd)).foldl (fun acc x => acc + x.2 * w x.1 * x.1) a =
      a + (vals.map (fun d => nd d * w d * d)).sum
  | [], a => by simp [present2]
  | d :: vals, a => by
    simp only [List.map_cons, present2, List.sum_cons]
    by_cases h : nd d = 0
    · simp [h, foldl_present w vals a]
    · have hb : Nat.beq (nd d) 0 = false := by
        cases hn : nd d with
        | zero => exact absurd hn h
        | succ n => rfl
      simp only [hb, Bool.false_eq_true, ite_false, List.foldl_cons, foldl_present w vals]
      omega

theorem dotN_map (g : ℕ → ℕ) : ∀ vals : List ℕ,
    dotN (vals.map nd) (vals.map g) = (vals.map (fun d => nd d * g d)).sum
  | [] => rfl
  | d :: vals => by simp only [List.map_cons, dotN, List.sum_cons, dotN_map g vals]

theorem zip_fst_snd {α β : Type} : ∀ p : List (α × β), (p.map Prod.fst).zip (p.map Prod.snd) = p
  | [] => rfl
  | x :: p => by simp only [List.map_cons, List.zip_cons_cons, zip_fst_snd p]

end Lists

/-! ## Graphs of the cell -/

variable [Cell]
set_option linter.concreteInstances false

variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]

theorem deg_gm (u : Fin Cell.N) : deg (graphMatrix G) u = (G.degree u : ℤ) := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  simp only [deg, graphMatrix, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro w _
  split_ifs <;> simp

theorem beta_eq (d : ℤ) : beta Cell.N (CR : ℤ) (CB : ℤ) d = fZ d := by
  simp only [beta, fZ, NV]
  ring

omit [DecidableRel G.Adj] in
theorem avoiding_cell (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) :
    Avoiding (CR : ℤ) (CB : ℤ) (graphMatrix G) := by
  have hm := Cell.m_pos
  have hn := Cell.n_pos
  refine avoiding_graphMatrix ?_ ?_ G red blue
  · simp only [CR]; omega
  · simp only [CB]; omega

/-- The budget bounds the ordered red triangles from below. -/
theorem tri_lower (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) :
    (CR : ℤ) * (∑ u, (G.degree u : ℤ)) - ∑ u, fZ (G.degree u) ≤ tripleSum (tri (graphMatrix G)) := by
  have h := avoiding_cell G red blue
  have := triangle_lower h
  rw [global_deficit_sum (CR : ℤ) (CB : ℤ) h.symm] at this
  simpa only [deg_gm, beta_eq] using this

/-- Among three distinct vertices, at most `nDeg x` have degree `x`. -/
theorem count_three (i j l : Fin Cell.N) (hij : i ≠ j) (hjl : j ≠ l) (hli : l ≠ i) (x : ℕ) :
    List.count x [G.degree i, G.degree j, G.degree l] ≤ nDeg G x := by
  classical
  have hnd : ([i, j, l] : List (Fin Cell.N)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hij, hli.symm⟩, hjl, not_false⟩
  have e : [G.degree i, G.degree j, G.degree l] = ([i, j, l] : List (Fin Cell.N)).map (fun u => G.degree u) := rfl
  rw [e, List.count, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hnd.filter _)]
  refine card_le_card (fun u hu => ?_)
  simp only [List.mem_toFinset, List.mem_filter, Function.comp, beq_iff_eq] at hu
  exact mem_filter.mpr ⟨mem_univ u, hu.2⟩

/-- A red triangle gives an admissible triple of the present list. -/
theorem tri_admissible (vals : List ℕ) (hs : vals.Pairwise (· < ·)) (hdeg : ∀ u, G.degree u ∈ vals)
    (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)
    (hc : 3 * ((CB : ℤ) + 5 * CR) ≤ 2 * ((Cell.N : ℤ) + 2 * CR + 1)) (w : ℕ → ℕ) (i j l : Fin Cell.N)
    (hij : graphMatrix G i j = 1) (hjl : graphMatrix G j l = 1) (hli : graphMatrix G l i = 1) :
    minTri w (Cell.N + 2 * CR + 1) (present2 vals (vals.map (nDeg G))) ≤
        w (G.degree i) + w (G.degree j) + w (G.degree l) ∧
      ∀ u ∈ [i, j, l], ∃ y ∈ present2 vals (vals.map (nDeg G)), y.1 = G.degree u := by
  classical
  have h := avoiding_cell G red blue
  have hnd : vals.Nodup := hs.imp (fun h => Nat.ne_of_lt h)
  have nij := red_ne h hij
  have njl := red_ne h hjl
  have nli := red_ne h hli
  set ds := [G.degree i, G.degree j, G.degree l] with hds
  set p := present2 vals (vals.map (nDeg G)) with hp
  have hsum : G.degree i + G.degree j + G.degree l ≤ Cell.N + 2 * CR + 1 := by
    have := tri_deg_le h hc hij hjl hli
    simp only [deg_gm] at this
    omega
  have hcount : ∀ x ∈ ds, List.count x ds ≤ List.count x (expand p) := by
    intro x hx
    rw [hp, count_expand (nDeg G) x vals hnd]
    have hxv : x ∈ vals := by
      simp only [hds, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact hdeg _
    rw [ite_eq_left hxv]
    exact count_three G i j l nij njl nli x
  have hsub : ds <+~ expand p := List.subperm_ext_iff.mpr hcount
  set s := ds.insertionSort (· ≤ ·) with hsd
  have hperm : s ~ ds := List.perm_insertionSort _ ds
  have hsl : s <+ expand p :=
    List.sublist_of_subperm_of_pairwise (hperm.subperm.trans hsub) (List.pairwise_insertionSort _ ds)
      (hp ▸ expand_pairwise (nDeg G) vals hs)
  obtain ⟨a, c, d, hacd⟩ := List.length_eq_three.mp (by rw [hperm.length_eq]; rfl : s.length = 3)
  have e1 : a + c + d = G.degree i + G.degree j + G.degree l := by
    have := hperm.sum_eq
    rw [hacd] at this
    simpa [hds, add_assoc] using this
  have e2 : w a + w c + w d = w (G.degree i) + w (G.degree j) + w (G.degree l) := by
    have := (hperm.map w).sum_eq
    rw [hacd] at this
    simpa [hds, add_assoc] using this
  refine ⟨?_, ?_⟩
  · rw [← e2]
    exact minTri_le w _ p a c d (hacd ▸ hsl) (by omega)
  · intro u hu
    have hmem : G.degree u ∈ ds := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> simp [hds]
    exact mem_expand (hsub.subset hmem)

/-- `closeW` cannot accept the histogram of a graph of the cell. -/
theorem closeW_sound (vals : List ℕ) (hs : vals.Pairwise (· < ·)) (hdeg : ∀ u, G.degree u ∈ vals)
    (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)
    (hc : 3 * ((CB : ℤ) + 5 * CR) ≤ 2 * ((Cell.N : ℤ) + 2 * CR + 1)) (w : ℕ → ℕ) (S D : ℕ)
    (hS : (S : ℤ) = ∑ u, fZ (G.degree u)) (hD : (D : ℤ) = ∑ u, (G.degree u : ℤ))
    (hw : closeW w (present2 vals (vals.map (nDeg G))) S D = true) : False := by
  classical
  have h := avoiding_cell G red blue
  have hnd : vals.Nodup := hs.imp (fun h => Nat.ne_of_lt h)
  have lower := tri_lower G red blue
  rw [← hS, ← hD] at lower
  have adm := fun i j l hij hjl hli => tri_admissible G vals hs hdeg red blue hc w i j l hij hjl hli
  have hfold := foldl_present (nDeg G) w vals 0
  generalize present2 vals (vals.map (nDeg G)) = p at hw adm hfold
  simp only [closeW, forceNat_eq] at hw
  by_cases hinf : Nat.ble INF (minTri w (Cell.N + 2 * CR + 1) p) = true
  · rw [ite_eq_left hinf] at hw
    simp only [Bool.and_eq_true, List.all_eq_true] at hw
    obtain ⟨hall, hlt⟩ := hw
    have hno : ∀ i j l, graphMatrix G i j = 1 → graphMatrix G j l = 1 → graphMatrix G l i = 1 → False := by
      intro i j l hij hjl hli
      obtain ⟨hle, hm⟩ := adm i j l hij hjl hli
      have b1 : w (G.degree i) ≤ 1000 := by
        obtain ⟨y, hy, e⟩ := hm i (by simp)
        rw [← e]; exact Nat.le_of_ble_eq_true (hall y hy)
      have b2 : w (G.degree j) ≤ 1000 := by
        obtain ⟨y, hy, e⟩ := hm j (by simp)
        rw [← e]; exact Nat.le_of_ble_eq_true (hall y hy)
      have b3 : w (G.degree l) ≤ 1000 := by
        obtain ⟨y, hy, e⟩ := hm l (by simp)
        rw [← e]; exact Nat.le_of_ble_eq_true (hall y hy)
      have := Nat.le_of_ble_eq_true hinf
      simp only [INF] at this
      omega
    rw [tripleSum_zero h hno] at lower
    have h1 : S + 1 ≤ CR * D := Nat.le_of_ble_eq_true hlt
    have h2 : (S : ℤ) + 1 ≤ (CR : ℤ) * (D : ℤ) := by exact_mod_cast h1
    omega
  · rw [ite_eq_right hinf] at hw
    have hlt : 3 * CR * (p.foldl (fun acc x => acc + x.2 * w x.1 * x.1) 0) + minTri w (Cell.N + 2 * CR + 1) p * S + 1 ≤
        minTri w (Cell.N + 2 * CR + 1) p * (CR * D) := Nat.le_of_ble_eq_true hw
    generalize minTri w (Cell.N + 2 * CR + 1) p = w0 at hlt adm
    have up := weighted_sum_gen h (fun i => (w (G.degree i) : ℤ)) (fun i => Int.natCast_nonneg _) (w0 : ℤ)
      (fun i j l hij hjl hli => by
        have := (adm i j l hij hjl hli).1
        exact_mod_cast this)
    have hF : ∑ i, (w (G.degree i) : ℤ) * ((CR : ℤ) * deg (graphMatrix G) i) =
        (CR : ℤ) * ((p.foldl (fun acc x => acc + x.2 * w x.1 * x.1) 0 : ℕ) : ℤ) := by
      rw [hfold, zero_add, Nat.cast_list_sum, List.map_map]
      have := sum_fiber (fun u => G.degree u) vals hnd hdeg (fun d => (CR : ℤ) * ((w d : ℤ) * (d : ℤ)))
      rw [show (∑ i, (w (G.degree i) : ℤ) * ((CR : ℤ) * deg (graphMatrix G) i)) =
        ∑ u, (CR : ℤ) * ((w (G.degree u) : ℤ) * (G.degree u : ℤ)) from
        sum_congr rfl (fun u _ => by rw [deg_gm]; ring), this, ← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro d _
      simp only [Function.comp, nDeg]
      push_cast
      ring
    rw [hF] at up
    have l2 : (w0 : ℤ) * ((CR : ℤ) * D - S) ≤ w0 * tripleSum (tri (graphMatrix G)) :=
      mul_le_mul_of_nonneg_left lower (Int.natCast_nonneg _)
    have hlt' : ((3 * CR * (p.foldl (fun acc x => acc + x.2 * w x.1 * x.1) 0) + w0 * S + 1 : ℕ) : ℤ) ≤
        ((w0 * (CR * D) : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at hlt'
    nlinarith [l2, up, hlt']

/-- `closeA` cannot accept the histogram of a graph of the cell. -/
theorem closeA_sound (vals : List ℕ) (hs : vals.Pairwise (· < ·)) (hdeg : ∀ u, G.degree u ∈ vals)
    (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)
    (hc : 3 * ((CB : ℤ) + 5 * CR) ≤ 2 * ((Cell.N : ℤ) + 2 * CR + 1)) (ks : List ℕ)
    (tab : List (List ℕ × List (List ℕ))) (S D : ℕ)
    (hS : (S : ℤ) = ∑ u, fZ (G.degree u)) (hD : (D : ℤ) = ∑ u, (G.degree u : ℤ))
    (hA : closeA ks tab (present2 vals (vals.map (nDeg G))) S D = true) : False := by
  simp only [closeA, Bool.or_eq_true, List.any_eq_true] at hA
  rcases hA with ⟨k, _, hk⟩ | hA
  · exact closeW_sound G vals hs hdeg red blue hc _ S D hS hD hk
  · split at hA
    · obtain ⟨ws, _, hws⟩ := List.any_eq_true.mp hA
      exact closeW_sound G vals hs hdeg red blue hc _ S D hS hD hws
    · exact Bool.false_ne_true hA

end LeapsInBounds.Proofs.BookRamseyGen
