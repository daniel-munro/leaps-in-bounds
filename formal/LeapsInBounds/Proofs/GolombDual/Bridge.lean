import LeapsInBounds.Proofs.GolombDual.Checker
import LeapsInBounds.Statements.Golomb
import LeapsInBounds.Proofs.GolombWindowFive

/-!
# Polymatroid LP-dual bridge for Golomb ruler lower bounds

Certifies `LeapsInBounds.Golomb.LowerBound n L` from any weighted family of row-interval
index-pair sets accepted by `LeapsInBounds.Proofs.GolombDual.Checker.checkDual`.

Directly reuses `LeapsInBounds.Proofs.GolombWindowFive.pairSum` and
`LeapsInBounds.Proofs.GolombWindowFive.pair_sum_lower`.
-/

namespace LeapsInBounds.Proofs.GolombDual.Bridge
open LeapsInBounds.Proofs.GolombDual.Checker LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombWindowFive

private theorem setSizeGo_add (rows : List (Nat × Nat)) (acc : Nat) :
    setSizeGo rows acc = acc + setSizeGo rows 0 := by
  induction rows generalizing acc with
  | nil => simp [setSizeGo]
  | cons r rest ih =>
    rcases r with ⟨i, hi⟩
    simp only [setSizeGo]
    rw [ih (acc + (hi - i)), ih (0 + (hi - i))]
    omega

private theorem countCoveringGo_add (k : Nat) (rows : List (Nat × Nat)) (acc : Nat) :
    countCoveringGo k rows acc = acc + countCoveringGo k rows 0 := by
  induction rows generalizing acc with
  | nil => simp [countCoveringGo]
  | cons r rest ih =>
    rcases r with ⟨i, hi⟩
    simp only [countCoveringGo]
    split
    · rw [ih (acc + (hi - k)), ih (0 + (hi - k))]; omega
    · rw [ih acc]

private theorem colCoverageGo_add (k : Nat) (sets : List (Nat × List (Nat × Nat))) (acc : Nat) :
    colCoverageGo k sets acc = acc + colCoverageGo k sets 0 := by
  induction sets generalizing acc with
  | nil => simp [colCoverageGo]
  | cons entry rest ih =>
    rcases entry with ⟨w, rows⟩
    simp only [colCoverageGo]
    rw [ih (acc + w * countCoveringGo k rows 0), ih (0 + w * countCoveringGo k rows 0)]
    omega

private theorem dualRhsGo_add (sets : List (Nat × List (Nat × Nat))) (acc : Nat) :
    dualRhsGo sets acc = acc + dualRhsGo sets 0 := by
  induction sets generalizing acc with
  | nil => simp [dualRhsGo]
  | cons entry rest ih =>
    rcases entry with ⟨w, rows⟩
    simp only [dualRhsGo]
    rw [ih (acc + w * (setSizeGo rows 0 * (setSizeGo rows 0 + 1) / 2)),
        ih (0 + w * (setSizeGo rows 0 * (setSizeGo rows 0 + 1) / 2))]
    omega

private theorem checkRowsFrom_spec {n prevI : Nat} {rows : List (Nat × Nat)}
    (h : checkRowsFrom n prevI rows = true) :
    (∀ r ∈ rows, r.1 < r.2 ∧ r.2 < n) ∧
    (∀ r ∈ rows, prevI < r.1) ∧
    rows.Pairwise (fun r1 r2 => r1.1 < r2.1) := by
  induction rows generalizing prevI with
  | nil =>
    exact ⟨(by intro r hr; cases hr), (by intro r hr; cases hr), List.Pairwise.nil⟩
  | cons r rest ih =>
    rcases r with ⟨i, hi⟩
    simp only [checkRowsFrom] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, Nat.blt_eq] at hcond
      rcases hcond with ⟨⟨hpi, hihi⟩, hhin⟩
      obtain ⟨hbd, hgt, hpw⟩ := ih h
      refine ⟨?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hmem
        · exact ⟨hihi, hhin⟩
        · exact hbd q hmem
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hmem
        · exact hpi
        · exact Nat.lt_trans hpi (hgt q hmem)
      · exact List.pairwise_cons.mpr ⟨hgt, hpw⟩
    · cases h

private theorem checkRows_spec {n : Nat} {rows : List (Nat × Nat)}
    (h : checkRows n rows = true) :
    (∀ r ∈ rows, r.1 < r.2 ∧ r.2 < n) ∧
    rows.Pairwise (fun r1 r2 => r1.1 < r2.1) := by
  cases rows with
  | nil =>
    exact ⟨(by intro r hr; cases hr), List.Pairwise.nil⟩
  | cons r rest =>
    rcases r with ⟨i, hi⟩
    simp only [checkRows] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, Nat.blt_eq] at hcond
      rcases hcond with ⟨hihi, hhin⟩
      obtain ⟨hbd, hgt, hpw⟩ := checkRowsFrom_spec h
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hmem
        · exact ⟨hihi, hhin⟩
        · exact hbd q hmem
      · exact List.pairwise_cons.mpr ⟨hgt, hpw⟩
    · cases h

private theorem checkCols_spec {sets : List (Nat × List (Nat × Nat))} {M m : Nat}
    (h : checkCols sets M m = true) :
    ∀ k < m, colCoverageGo k sets 0 ≤ M := by
  induction m with
  | zero =>
    intro k hk; omega
  | succ m ih =>
    simp only [checkCols] at h
    split at h
    · rename_i hcol
      simp only [Nat.ble_eq] at hcol
      intro k hk
      by_cases hkm : k = m
      · subst hkm; exact hcol
      · exact ih h k (by omega)
    · cases h

private theorem sum_range_one_add (m : Nat) :
    (∑ k ∈ Finset.range m, (1 + (k : ℤ))) = ((m * (m + 1) / 2 : Nat) : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
      have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    rw [hstep]
    push_cast
    ring

private theorem int_mul_sum_range (c : ℤ) (m : Nat) (f : Nat → ℤ) :
    c * (∑ k ∈ Finset.range m, f k) = ∑ k ∈ Finset.range m, c * f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]

private def gap {n : Nat} (a : Fin n → ℕ) (k : Nat) : ℤ :=
  if h : k + 1 < n then (a ⟨k + 1, h⟩ : ℤ) - (a ⟨k, Nat.lt_of_succ_lt h⟩ : ℤ) else 0

private theorem sum_range_gap {n : Nat} (a : Fin n → ℕ) (m : Nat) (hm : m < n) :
    (∑ k ∈ Finset.range m, gap a k) = (a ⟨m, hm⟩ : ℤ) - (a ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le m) hm⟩ : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (Nat.lt_of_succ_lt hm)]
    simp only [gap, hm, ↓reduceDIte]
    ring

private theorem diff_eq_sum_gap {n : Nat} (a : Fin n → ℕ) {i j : Nat}
    (hij : i < j) (hjn : j < n) :
    (a ⟨j, hjn⟩ : ℤ) - (a ⟨i, Nat.lt_trans hij hjn⟩ : ℤ) =
    ∑ k ∈ Finset.range (n - 1), (if i ≤ k ∧ k < j then (1 : ℤ) else 0) * gap a k := by
  have h1 : (∑ k ∈ Finset.range (n - 1), (if k < j then (1 : ℤ) else 0) * gap a k) =
      (a ⟨j, hjn⟩ : ℤ) - (a ⟨0, by omega⟩ : ℤ) := by
    rw [← sum_range_gap a j hjn]
    have hsplit : ∑ k ∈ Finset.range (n - 1), (if k < j then gap a k else 0) =
        ∑ k ∈ Finset.range j, gap a k := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    simpa [one_mul, zero_mul] using hsplit
  have h2 : (∑ k ∈ Finset.range (n - 1), (if k < i then (1 : ℤ) else 0) * gap a k) =
      (a ⟨i, Nat.lt_trans hij hjn⟩ : ℤ) - (a ⟨0, by omega⟩ : ℤ) := by
    rw [← sum_range_gap a i (Nat.lt_trans hij hjn)]
    have hsplit : ∑ k ∈ Finset.range (n - 1), (if k < i then gap a k else 0) =
        ∑ k ∈ Finset.range i, gap a k := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    simpa [one_mul, zero_mul] using hsplit
  have hsub : (∑ k ∈ Finset.range (n - 1), (if i ≤ k ∧ k < j then (1 : ℤ) else 0) * gap a k) =
      (∑ k ∈ Finset.range (n - 1), (if k < j then (1 : ℤ) else 0) * gap a k) -
      (∑ k ∈ Finset.range (n - 1), (if k < i then (1 : ℤ) else 0) * gap a k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    by_cases hkj : k < j <;> by_cases hki : k < i
    · simp [hkj, hki]
    · have : i ≤ k ∧ k < j := by omega
      simp [hkj, hki, this]
    · omega
    · simp [hkj, hki]
  rw [hsub, h1, h2]
  ring

/-- Expand a single row `(i, i + m)` into `m` pairs `(i, i + 1), ..., (i, i + m)`. -/
private def rowFinset (n i : Nat) : (m : Nat) → i + m < n → Finset (Fin n × Fin n)
  | 0, _ => ∅
  | m + 1, hm =>
    insert (⟨i, by omega⟩, ⟨i + m + 1, hm⟩) (rowFinset n i m (by omega))

private theorem rowFinset_mem {n i m : Nat} {hm : i + m < n} {p : Fin n × Fin n}
    (hp : p ∈ rowFinset n i m hm) : p.1.1 = i ∧ i < p.2.1 ∧ p.2.1 ≤ i + m := by
  induction m with
  | zero => simp [rowFinset] at hp
  | succ m ih =>
    simp only [rowFinset, Finset.mem_insert] at hp
    rcases hp with rfl | hmem
    · exact ⟨rfl, by dsimp; omega, by dsimp; omega⟩
    · obtain ⟨h1, h2, h3⟩ := ih hmem
      exact ⟨h1, h2, by omega⟩

private theorem rowFinset_card (n i m : Nat) (hm : i + m < n) :
    (rowFinset n i m hm).card = m := by
  induction m with
  | zero => simp [rowFinset]
  | succ m ih =>
    simp only [rowFinset]
    have hnot : (⟨i, by omega⟩, ⟨i + m + 1, hm⟩) ∉ rowFinset n i m (by omega) := by
      intro hmem
      obtain ⟨_, _, hle⟩ := rowFinset_mem hmem
      dsimp at hle
      omega
    rw [Finset.card_insert_of_notMem hnot, ih]

private theorem pairSum_rowFinset {n i m : Nat} (a : Fin n → ℕ) (hm : i + m < n) :
    pairSum a (rowFinset n i m hm) =
      ∑ k ∈ Finset.range (n - 1),
        ((if i ≤ k ∧ k < i + m then (i + m - k : Nat) else 0 : Nat) : ℤ) * gap a k := by
  induction m with
  | zero =>
    simp only [rowFinset, pairSum, Finset.sum_empty, Nat.add_zero]
    symm
    refine Finset.sum_eq_zero ?_
    intro k _
    have hne : ¬ (i ≤ k ∧ k < i) := by omega
    simp [hne]
  | succ m ih =>
    simp only [rowFinset]
    have hnot : (⟨i, by omega⟩, ⟨i + m + 1, hm⟩) ∉ rowFinset n i m (by omega) := by
      intro hmem
      obtain ⟨_, _, hle⟩ := rowFinset_mem hmem
      dsimp at hle
      omega
    unfold pairSum
    rw [Finset.sum_insert hnot]
    change ((a ⟨i + m + 1, hm⟩ : ℤ) - (a ⟨i, by omega⟩ : ℤ)) +
      pairSum a (rowFinset n i m (by omega)) = _
    rw [diff_eq_sum_gap a (i := i) (j := i + m + 1) (by omega) hm, ih (by omega), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    by_cases h1 : i ≤ k ∧ k < i + m
    · have h2 : i ≤ k ∧ k < i + (m + 1) := by omega
      have h3 : i ≤ k ∧ k < i + m + 1 := by omega
      have hsub : i + (m + 1) - k = 1 + (i + m - k) := by omega
      simp only [h1, h2, h3, and_self, ↓reduceIte, hsub, Nat.cast_add, Nat.cast_one]
      ring
    · by_cases h2 : i ≤ k ∧ k < i + (m + 1)
      · have h3 : i ≤ k ∧ k < i + m + 1 := by omega
        have hsub : i + (m + 1) - k = 1 := by omega
        rw [ite_eq_left h3, ite_eq_right h1, ite_eq_left h2, hsub]
        simp
      · have h3 : ¬ (i ≤ k ∧ k < i + m + 1) := by omega
        rw [ite_eq_right h3, ite_eq_right h1, ite_eq_right h2]
        simp

/-- Expand a list of row-intervals into a `Finset (Fin n × Fin n)`. -/
private def expandRows (n : Nat) : List (Nat × Nat) → Finset (Fin n × Fin n)
  | [] => ∅
  | (i, hi) :: rest =>
    if h : i < hi ∧ hi < n then
      rowFinset n i (hi - i) (by omega) ∪ expandRows n rest
    else
      expandRows n rest

private theorem expandRows_mem_fst_gt {n bound : Nat} {rows : List (Nat × Nat)}
    (hgt : ∀ r ∈ rows, bound < r.1) {p : Fin n × Fin n} (hp : p ∈ expandRows n rows) :
    bound < p.1.1 := by
  induction rows with
  | nil => simp [expandRows] at hp
  | cons r rest ih =>
    rcases r with ⟨i, hi⟩
    have hi_gt : bound < i := hgt (i, hi) (List.mem_cons_self ..)
    have hgt' : ∀ q ∈ rest, bound < q.1 := fun q hq => hgt q (List.mem_cons_of_mem _ hq)
    simp only [expandRows] at hp
    split at hp
    · rcases Finset.mem_union.mp hp with hrow | hrest
      · obtain ⟨h1, _, _⟩ := rowFinset_mem hrow
        omega
      · exact ih hgt' hrest
    · exact ih hgt' hp

private theorem expandRows_spec {n : Nat} (a : Fin n → ℕ) {rows : List (Nat × Nat)}
    (hbd : ∀ r ∈ rows, r.1 < r.2 ∧ r.2 < n)
    (hpw : rows.Pairwise (fun r1 r2 => r1.1 < r2.1)) :
    (expandRows n rows).card = setSizeGo rows 0 ∧
    (∀ p ∈ expandRows n rows, p.1 < p.2) ∧
    pairSum a (expandRows n rows) =
      ∑ k ∈ Finset.range (n - 1), (countCoveringGo k rows 0 : ℤ) * gap a k := by
  induction rows with
  | nil =>
    exact ⟨rfl, (by intro p hp; simp [expandRows] at hp), by simp [expandRows, pairSum, countCoveringGo]⟩
  | cons r rest ih =>
    rcases r with ⟨i, hi⟩
    have h0 : i < hi ∧ hi < n := hbd (i, hi) (List.mem_cons_self ..)
    have hbd' : ∀ q ∈ rest, q.1 < q.2 ∧ q.2 < n := fun q hq => hbd q (List.mem_cons_of_mem _ hq)
    obtain ⟨hgt, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hcard', hlt', hsum'⟩ := ih hbd' hpw'
    have hdisj : Disjoint (rowFinset n i (hi - i) (by omega)) (expandRows n rest) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨h1, _, _⟩ := rowFinset_mem hp1
      have h2 := expandRows_mem_fst_gt hgt hp2
      omega
    simp only [expandRows, h0, and_self, ↓reduceDIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, rowFinset_card, hcard']
      simp only [setSizeGo, Nat.zero_add]
      rw [setSizeGo_add rest (hi - i)]
    · intro p hp
      rcases Finset.mem_union.mp hp with hrow | hrest
      · obtain ⟨h1, h2, _⟩ := rowFinset_mem hrow
        show p.1.1 < p.2.1
        omega
      · exact hlt' p hrest
    · unfold pairSum
      rw [Finset.sum_union hdisj]
      change pairSum a (rowFinset n i (hi - i) (by omega)) + pairSum a (expandRows n rest) = _
      rw [pairSum_rowFinset a (by omega), hsum', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      have him : i + (hi - i) = hi := by omega
      simp only [countCoveringGo]
      by_cases hc : i ≤ k ∧ k < hi
      · have hbool : (Nat.ble i k && Nat.blt k hi) = true := by
          simp [Nat.ble_eq, Nat.blt_eq, hc]
        rw [hbool]
        simp only [↓reduceIte, him, hc, and_self, Nat.zero_add]
        rw [countCoveringGo_add k rest (hi - k)]
        push_cast
        ring
      · have hbool : (Nat.ble i k && Nat.blt k hi) = false := by
          by_cases h1 : i ≤ k
          · have h2 : ¬ k < hi := fun hlt => hc ⟨h1, hlt⟩
            have hb : Nat.blt k hi = false := by
              cases h : Nat.blt k hi
              · rfl
              · exact absurd (Nat.blt_eq.mp h) h2
            simp [hb]
          · have hb : Nat.ble i k = false := by
              cases h : Nat.ble i k
              · rfl
              · exact absurd (Nat.ble_eq.mp h) h1
            simp [hb]
        rw [hbool]
        simp only [Bool.false_eq_true, ↓reduceIte, him, hc, Nat.cast_zero, zero_mul, zero_add]

private theorem dualRhs_le_colCoverage_sum {n : Nat} {s : Finset ℕ} (hs : s.card = n)
    (hg : IsGolomb s) {sets : List (Nat × List (Nat × Nat))}
    (hsets : checkAllRows n sets = true) :
    (dualRhsGo sets 0 : ℤ) ≤
      ∑ k ∈ Finset.range (n - 1), (colCoverageGo k sets 0 : ℤ) * gap (s.orderEmbOfFin hs) k := by
  induction sets with
  | nil =>
    simp [dualRhsGo, colCoverageGo]
  | cons entry rest ih =>
    rcases entry with ⟨w, rows⟩
    simp only [checkAllRows] at hsets
    split at hsets
    · rename_i hrows
      obtain ⟨hbd, hpw⟩ := checkRows_spec hrows
      obtain ⟨hcard, hlt, hsum_eq⟩ := expandRows_spec (s.orderEmbOfFin hs) hbd hpw
      have hpl := pair_sum_lower hs hg (expandRows n rows) hlt
      rw [hcard, sum_range_one_add, hsum_eq] at hpl
      have hw : (0 : ℤ) ≤ (w : ℤ) := Nat.cast_nonneg w
      have hmul : (w : ℤ) * ((setSizeGo rows 0 * (setSizeGo rows 0 + 1) / 2 : Nat) : ℤ) ≤
          (w : ℤ) * ∑ k ∈ Finset.range (n - 1), (countCoveringGo k rows 0 : ℤ) * gap (s.orderEmbOfFin hs) k :=
        mul_le_mul_of_nonneg_left hpl hw
      have hrest := ih hsets
      have hstep_rhs : (dualRhsGo ((w, rows) :: rest) 0 : ℤ) =
          (w : ℤ) * ((setSizeGo rows 0 * (setSizeGo rows 0 + 1) / 2 : Nat) : ℤ) +
          (dualRhsGo rest 0 : ℤ) := by
        simp only [dualRhsGo]
        rw [dualRhsGo_add]
        push_cast
        ring
      have hsum : (dualRhsGo ((w, rows) :: rest) 0 : ℤ) ≤
          ((w : ℤ) * ∑ k ∈ Finset.range (n - 1), (countCoveringGo k rows 0 : ℤ) * gap (s.orderEmbOfFin hs) k) +
          ∑ k ∈ Finset.range (n - 1), (colCoverageGo k rest 0 : ℤ) * gap (s.orderEmbOfFin hs) k := by
        rw [hstep_rhs]
        exact add_le_add hmul hrest
      refine le_trans hsum ?_
      rw [int_mul_sum_range, ← Finset.sum_add_distrib]
      refine le_of_eq (Finset.sum_congr rfl ?_)
      intro k _
      simp only [colCoverageGo, Nat.zero_add]
      rw [colCoverageGo_add k rest (w * countCoveringGo k rows 0)]
      push_cast
      ring
    · cases hsets

/-- Soundness of `Checker.checkDual` against `LeapsInBounds.Golomb.LowerBound`.
Reuses `LeapsInBounds.Proofs.GolombWindowFive.pairSum` and `pair_sum_lower`. -/
theorem lowerBound_of_checkDual {n L M : Nat} {sets : List (Nat × List (Nat × Nat))}
    (h : checkDual n L M sets = true) : LowerBound n L := by
  unfold checkDual at h
  by_cases hL0 : L = 0
  · subst hL0
    simp only [beq_self_eq_true, ↓reduceIte, Nat.ble_eq] at h
    intro s hs _
    let a := s.orderEmbOfFin hs
    exact ⟨a ⟨0, by omega⟩, s.orderEmbOfFin_mem hs _, a ⟨0, by omega⟩, s.orderEmbOfFin_mem hs _, Nat.zero_le _⟩
  · have hLne : (L == 0) = false := beq_false_of_ne hL0
    rw [hLne] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    rcases h with ⟨⟨⟨⟨hn2, hMpos⟩, hall⟩, hcols⟩, hstrict⟩
    have hcol_le := checkCols_spec hcols
    intro s hs hg
    let a := s.orderEmbOfFin hs
    have hlower := dualRhs_le_colCoverage_sum hs hg hall
    have hgap_nonneg : ∀ k ∈ Finset.range (n - 1), (0 : ℤ) ≤ gap a k := by
      intro k hk
      have hk' : k + 1 < n := by
        have := Finset.mem_range.mp hk
        omega
      simp only [gap, hk', ↓reduceDIte]
      have hmono : a ⟨k, Nat.lt_of_succ_lt hk'⟩ ≤ a ⟨k + 1, hk'⟩ :=
        a.monotone (by show k ≤ k + 1; omega)
      omega
    have hupper :
        (∑ k ∈ Finset.range (n - 1), (colCoverageGo k sets 0 : ℤ) * gap a k) ≤
        ∑ k ∈ Finset.range (n - 1), (M : ℤ) * gap a k := by
      refine Finset.sum_le_sum ?_
      intro k hk
      have hle : (colCoverageGo k sets 0 : ℤ) ≤ (M : ℤ) :=
        Int.ofNat_le.mpr (hcol_le k (Finset.mem_range.mp hk))
      exact mul_le_mul_of_nonneg_right hle (hgap_nonneg k hk)
    have htele :
        (∑ k ∈ Finset.range (n - 1), (M : ℤ) * gap a k) =
        (M : ℤ) * ((a ⟨n - 1, by omega⟩ : ℤ) - (a ⟨0, by omega⟩ : ℤ)) := by
      rw [← int_mul_sum_range, sum_range_gap a (n - 1) (by omega)]
    have hcomb : (dualRhsGo sets 0 : ℤ) ≤
        (M : ℤ) * ((a ⟨n - 1, by omega⟩ : ℤ) - (a ⟨0, by omega⟩ : ℤ)) :=
      le_trans hlower (le_trans hupper (le_of_eq htele))
    have hends : a ⟨0, by omega⟩ ≤ a ⟨n - 1, by omega⟩ :=
      a.monotone (by show 0 ≤ n - 1; omega)
    have hstrict_z : (M : ℤ) * ((L - 1 : Nat) : ℤ) < (dualRhsGo sets 0 : ℤ) := by
      exact_mod_cast hstrict
    have hdiff_gt : (L - 1 : Nat) < a ⟨n - 1, by omega⟩ - a ⟨0, by omega⟩ := by
      have hlt_mul : (M : ℤ) * ((L - 1 : Nat) : ℤ) <
          (M : ℤ) * ((a ⟨n - 1, by omega⟩ - a ⟨0, by omega⟩ : Nat) : ℤ) := by
        have hcast : ((a ⟨n - 1, by omega⟩ - a ⟨0, by omega⟩ : Nat) : ℤ) =
            (a ⟨n - 1, by omega⟩ : ℤ) - (a ⟨0, by omega⟩ : ℤ) := by omega
        rw [hcast]
        exact lt_of_lt_of_le hstrict_z hcomb
      have hMpos_z : (0 : ℤ) < (M : ℤ) := by omega
      exact Int.ofNat_lt.mp (lt_of_mul_lt_mul_left hlt_mul (le_of_lt hMpos_z))
    refine ⟨a ⟨0, by omega⟩, s.orderEmbOfFin_mem hs _, a ⟨n - 1, by omega⟩, s.orderEmbOfFin_mem hs _, ?_⟩
    omega

end LeapsInBounds.Proofs.GolombDual.Bridge
