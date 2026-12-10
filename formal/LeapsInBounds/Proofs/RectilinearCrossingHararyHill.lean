module

public import LeapsInBounds.Statements.RectilinearCrossing
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Harary–Hill Lower Bound for the Rectilinear Crossing Number

Formalizes the Ábrego–Fernández-Merchant (2005) / Lovász–Vesztergombi–Wagner–Welzl (2004)
lower bound on the rectilinear crossing number `cr̄(Kₙ)`:
`cr̄(Kₙ) ≥ ⌊n/2⌋ * ⌊(n-1)/2⌋ * ⌊(n-2)/2⌋ * ⌊(n-3)/2⌋ / 4` for all `n ≥ 5`.
-/

namespace LeapsInBounds.Proofs.RectilinearCrossingHararyHill

open LeapsInBounds.RectilinearCrossing Finset

section AllowableSequence

/-- Adjacent transposition at 0-indexed position `r` on `Fin n` (identity if `r + 1 ≥ n`). -/
def swapAt (n r : ℕ) : Equiv.Perm (Fin n) :=
  if h : r + 1 < n then Equiv.swap ⟨r, by omega⟩ ⟨r + 1, h⟩ else 1

/-- Apply a list of adjacent transpositions `r : ℕ` to `π : Equiv.Perm (Fin n)`
(mapping position to element). -/
def applySwaps {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ → Equiv.Perm (Fin n)
  | [] => π
  | r :: rs => applySwaps (π * swapAt n r) rs

lemma applySwaps_append {n : ℕ} (π : Equiv.Perm (Fin n)) (rs₁ rs₂ : List ℕ) :
    applySwaps π (rs₁ ++ rs₂) = applySwaps (applySwaps π rs₁) rs₂ := by
  induction rs₁ generalizing π with
  | nil => rfl
  | cons r rs ih => simp [applySwaps, ih]

lemma list_take_succ_eq_append {α : Type*} (l : List α) (t : ℕ) (ht : t < l.length) :
    l.take (t + 1) = l.take t ++ [l[t]] := by
  induction l generalizing t with
  | nil => simp at ht
  | cons a as ih =>
    cases t with
    | zero => simp
    | succ t =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      congr 1
      exact ih t (by simpa using ht)

/-- A transposition at `r : ℕ` is `k`-critical if `r < k` or `n - 1 - k ≤ r`. -/
def isCritical (n k r : ℕ) : Bool :=
  decide (r < k ∨ n - 1 - k ≤ r)

def criticalCount (n k : ℕ) (ts : List ℕ) : ℕ :=
  (ts.filter (isCritical n k)).length

/-- The reversal permutation on `Fin n`, mapping `i ↦ i.rev`. -/
def revPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

lemma revPerm_symm_apply {n : ℕ} (i : Fin n) : (revPerm n).symm i = i.rev := rfl

lemma card_lt_pairs (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p : Fin n × Fin n => p.1 < p.2).card =
      n * (n - 1) / 2 := by
  have h1 : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p : Fin n × Fin n => p.1 < p.2) =
      Finset.univ.biUnion (fun j : Fin n =>
        (Finset.univ.filter fun i : Fin n => i < j).map
          ⟨fun i => (i, j), fun x y h => (Prod.mk.inj h).1⟩) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · intro hab; exact ⟨b, a, hab, rfl⟩
    · rintro ⟨j, i, hij, h⟩; cases h; exact hij
  rw [h1, Finset.card_biUnion]
  · simp_rw [Finset.card_map]
    have h2 : ∀ j : Fin n, (Finset.univ.filter fun i : Fin n => i < j).card = j.1 := by
      intro j
      have : (Finset.univ.filter fun i : Fin n => i < j) =
          (Finset.range j.1).attach.map
            ⟨fun m => ⟨m.1, lt_trans (Finset.mem_range.mp m.2) j.2⟩,
              fun x y h => Subtype.ext (Fin.mk.inj h)⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hi; exact ⟨i.1, hi, Fin.ext rfl⟩
        · rintro ⟨m, hm, rfl⟩; exact hm
      rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
    simp_rw [h2]
    rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => x)]
    exact Finset.sum_range_id n
  · intro x _ y _ hxy
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rintro ⟨a, b⟩ ⟨_, _, hx⟩ ⟨_, _, hy⟩
    have h1 := (Prod.mk.inj hx).2
    have h2 := (Prod.mk.inj hy).2
    exact hxy (h1.trans h2.symm)

/-- Inversion set of `π : Equiv.Perm (Fin n)`: pairs `(x, y)` with `x < y` and `π.symm y < π.symm x`. -/
def invSet {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ π.symm p.2 < π.symm p.1

lemma invSet_one (n : ℕ) : invSet (1 : Equiv.Perm (Fin n)) = ∅ := by
  ext ⟨a, b⟩
  simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_and]
  intro h
  change ¬b < a
  exact h.not_gt

lemma invSet_revPerm (n : ℕ) :
    invSet (revPerm n) = Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 := by
  ext ⟨a, b⟩
  simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [revPerm_symm_apply, and_iff_left_iff_imp]
  intro hab
  rw [Fin.lt_def] at hab ⊢
  simp only [Fin.val_rev]
  omega

lemma invSet_swap_subset {n : ℕ} (π : Equiv.Perm (Fin n)) {r : ℕ} (hr : r + 1 < n) :
    invSet (π * swapAt n r) ⊆
      insert (if π ⟨r, by omega⟩ < π ⟨r + 1, hr⟩
              then (π ⟨r, by omega⟩, π ⟨r + 1, hr⟩)
              else (π ⟨r + 1, hr⟩, π ⟨r, by omega⟩)) (invSet π) := by
  have hswap : swapAt n r = Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩ := by simp [swapAt, hr]
  rw [hswap]
  let i₀ : Fin n := ⟨r, by omega⟩
  let i₁ : Fin n := ⟨r + 1, hr⟩
  let u := π i₀
  let v := π i₁
  intro ⟨a, b⟩ hab
  simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and] at hab
  simp only [Finset.mem_insert, invSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsymm : ∀ x, (π * Equiv.swap i₀ i₁).symm x = Equiv.swap i₀ i₁ (π.symm x) := fun _ => rfl
  rw [hsymm, hsymm] at hab
  by_cases ha : π.symm a = i₀ ∨ π.symm a = i₁ <;>
      by_cases hb : π.symm b = i₀ ∨ π.symm b = i₁
  · left
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exfalso; exact hab.1.ne (π.symm.injective (ha.trans hb.symm))
    · have hau : a = u := by simpa [u] using congrArg π ha
      have hbv : b = v := by simpa [v] using congrArg π hb
      subst hau hbv; split_ifs with h; rfl; exact absurd hab.1 h
    · have hav : a = v := by simpa [v] using congrArg π ha
      have hbu : b = u := by simpa [u] using congrArg π hb
      subst hav hbu; split_ifs with h; exact False.elim (hab.1.asymm h); rfl
    · exfalso; exact hab.1.ne (π.symm.injective (ha.trans hb.symm))
  · right; refine ⟨hab.1, ?_⟩
    have hnb : Equiv.swap i₀ i₁ (π.symm b) = π.symm b :=
      Equiv.swap_apply_of_ne_of_ne (fun h => hb (Or.inl h)) (fun h => hb (Or.inr h))
    rw [hnb] at hab
    have hne0 : (π.symm b).1 ≠ r := fun h => hb (Or.inl (Fin.ext h))
    have hne1 : (π.symm b).1 ≠ r + 1 := fun h => hb (Or.inr (Fin.ext h))
    have hlt := hab.2
    rcases ha with ha | ha
    · rw [ha, Equiv.swap_apply_left] at hlt; rw [ha, Fin.lt_def] at *
      change (π.symm b).1 < r; change (π.symm b).1 < r + 1 at hlt; omega
    · rw [ha, Equiv.swap_apply_right] at hlt; rw [ha, Fin.lt_def] at *
      change (π.symm b).1 < r + 1; change (π.symm b).1 < r at hlt; omega
  · right; refine ⟨hab.1, ?_⟩
    have hna : Equiv.swap i₀ i₁ (π.symm a) = π.symm a :=
      Equiv.swap_apply_of_ne_of_ne (fun h => ha (Or.inl h)) (fun h => ha (Or.inr h))
    rw [hna] at hab
    have hne0 : (π.symm a).1 ≠ r := fun h => ha (Or.inl (Fin.ext h))
    have hne1 : (π.symm a).1 ≠ r + 1 := fun h => ha (Or.inr (Fin.ext h))
    have hlt := hab.2
    rcases hb with hb | hb
    · rw [hb, Equiv.swap_apply_left] at hlt; rw [hb, Fin.lt_def] at *
      change r < (π.symm a).1; change r + 1 < (π.symm a).1 at hlt; omega
    · rw [hb, Equiv.swap_apply_right] at hlt; rw [hb, Fin.lt_def] at *
      change r + 1 < (π.symm a).1; change r < (π.symm a).1 at hlt; omega
  · right; refine ⟨hab.1, ?_⟩
    have hna : Equiv.swap i₀ i₁ (π.symm a) = π.symm a :=
      Equiv.swap_apply_of_ne_of_ne (fun h => ha (Or.inl h)) (fun h => ha (Or.inr h))
    have hnb : Equiv.swap i₀ i₁ (π.symm b) = π.symm b :=
      Equiv.swap_apply_of_ne_of_ne (fun h => hb (Or.inl h)) (fun h => hb (Or.inr h))
    rw [hna, hnb] at hab
    exact hab.2

lemma invSet_swap_card_le {n : ℕ} (π : Equiv.Perm (Fin n)) (r : ℕ) :
    (invSet (π * swapAt n r)).card ≤ (invSet π).card + 1 := by
  by_cases hr : r + 1 < n
  · exact (Finset.card_le_card (invSet_swap_subset π hr)).trans (Finset.card_insert_le _ _)
  · have hswap : swapAt n r = 1 := by simp [swapAt, hr]
    rw [hswap, mul_one]
    omega

lemma invSet_applySwaps_card_le {n : ℕ} (π : Equiv.Perm (Fin n)) (ts : List ℕ) :
    (invSet (applySwaps π ts)).card ≤ (invSet π).card + ts.length := by
  induction ts generalizing π with
  | nil => simp [applySwaps]
  | cons r rs ih =>
    simp only [applySwaps, List.length_cons]
    have h1 := ih (π * swapAt n r)
    have h2 := invSet_swap_card_le π r
    omega

lemma invSet_take_card (n : ℕ) (ts : List ℕ) (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2) (t : ℕ) (ht : t ≤ ts.length) :
    (invSet (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t))).card = t := by
  have h1 := invSet_applySwaps_card_le (1 : Equiv.Perm (Fin n)) (ts.take t)
  rw [invSet_one, Finset.card_empty, zero_add, List.length_take, min_eq_left ht] at h1
  have h2 := invSet_applySwaps_card_le (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t)) (ts.drop t)
  rw [← applySwaps_append, List.take_append_drop, hend, invSet_revPerm, card_lt_pairs,
    List.length_drop, ← hlen] at h2
  omega

lemma invSet_step_lt (n : ℕ) (ts : List ℕ) (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2) (t : ℕ) (ht : t < ts.length) :
    let π := applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t)
    let r := ts[t]
    ∃ hr : r + 1 < n, π ⟨r, by omega⟩ < π ⟨r + 1, hr⟩ ∧
      invSet (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take (t + 1))) =
        insert (π ⟨r, by omega⟩, π ⟨r + 1, hr⟩) (invSet π) := by
  intro π r
  have htake : ts.take (t + 1) = ts.take t ++ [r] := list_take_succ_eq_append ts t ht
  have hc0 : (invSet π).card = t := invSet_take_card n ts hend hlen t ht.le
  have hc1 : (invSet (π * swapAt n r)).card = t + 1 := by
    have := invSet_take_card n ts hend hlen (t + 1) ht
    rwa [htake, applySwaps_append, applySwaps, applySwaps] at this
  have hr : r + 1 < n := by
    by_contra hnr
    have hswap : swapAt n r = 1 := by simp [swapAt, hnr]
    rw [hswap, mul_one, hc0] at hc1
    omega
  refine ⟨hr, ?_, ?_⟩
  · by_contra hle
    have hge : π ⟨r + 1, hr⟩ < π ⟨r, by omega⟩ :=
      lt_of_le_of_ne (not_lt.mp hle) (π.injective.ne (by simp))
    have hin : (π ⟨r + 1, hr⟩, π ⟨r, by omega⟩) ∈ invSet π := by
      simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      exact ⟨hge, by simp [Fin.lt_def]⟩
    have hsub := invSet_swap_subset π hr
    simp [hge.not_gt] at hsub
    rw [insert_eq_of_mem hin] at hsub
    have := Finset.card_le_card hsub
    omega
  · have hlt : π ⟨r, by omega⟩ < π ⟨r + 1, hr⟩ := by
      by_contra hle
      have hge : π ⟨r + 1, hr⟩ < π ⟨r, by omega⟩ :=
        lt_of_le_of_ne (not_lt.mp hle) (π.injective.ne (by simp))
      have hin : (π ⟨r + 1, hr⟩, π ⟨r, by omega⟩) ∈ invSet π := by
        simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        exact ⟨hge, by simp [Fin.lt_def]⟩
      have hsub := invSet_swap_subset π hr
      simp [hge.not_gt] at hsub
      rw [insert_eq_of_mem hin] at hsub
      have := Finset.card_le_card hsub
      omega
    have hsub := invSet_swap_subset π hr
    simp [hlt] at hsub
    have hcard : (invSet (π * swapAt n r)).card =
        (insert (π ⟨r, by omega⟩, π ⟨r + 1, hr⟩) (invSet π)).card := by
      have hle := Finset.card_le_card hsub
      have hins : (insert (π ⟨r, by omega⟩, π ⟨r + 1, hr⟩) (invSet π)).card ≤ (invSet π).card + 1 :=
        Finset.card_insert_le _ _
      omega
    rw [htake, applySwaps_append, applySwaps, applySwaps]
    exact Finset.eq_of_subset_of_card_le hsub hcard.ge

lemma invSet_take_mono (n : ℕ) (ts : List ℕ) (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ ts.length) :
    invSet (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t₁)) ⊆
      invSet (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t₂)) := by
  have hstep : ∀ t, t < ts.length →
      invSet (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t)) ⊆
        invSet (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take (t + 1))) := by
    intro t ht
    obtain ⟨hr, _, heq⟩ := invSet_step_lt n ts hend hlen t ht
    rw [heq]
    exact Finset.subset_insert _ _
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  clear h12
  induction d with
  | zero => exact Subset.rfl
  | succ d ih =>
    exact (ih (by omega)).trans (hstep (t₁ + d) (by omega))

lemma swappedPair_injective (n : ℕ) (ts : List ℕ) (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2) {t₁ t₂ : ℕ} (ht1 : t₁ < ts.length) (ht2 : t₂ < ts.length)
    (hne : t₁ ≠ t₂)
    (hr₁ : ts[t₁] + 1 < n) (hr₂ : ts[t₂] + 1 < n) :
    (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t₁) ⟨ts[t₁], by omega⟩,
      applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t₁) ⟨ts[t₁] + 1, hr₁⟩) ≠
    (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t₂) ⟨ts[t₂], by omega⟩,
      applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t₂) ⟨ts[t₂] + 1, hr₂⟩) := by
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · intro heq
    have hgt : t₂ < t₁ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    exact this ht2 ht1 hne.symm hr₂ hr₁ hgt heq.symm
  intro heq
  obtain ⟨hr1', hlt1, heq1⟩ := invSet_step_lt n ts hend hlen t₁ ht1
  have hin1 : (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t₁) ⟨ts[t₁], by omega⟩,
      applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t₁) ⟨ts[t₁] + 1, hr₁⟩) ∈
      invSet (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take (t₁ + 1))) := by
    rw [heq1]
    exact Finset.mem_insert_self _ _
  have hin2 : (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t₁) ⟨ts[t₁], by omega⟩,
      applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t₁) ⟨ts[t₁] + 1, hr₁⟩) ∈
      invSet (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t₂)) :=
    invSet_take_mono n ts hend hlen hlt ht2.le hin1
  rw [heq] at hin2
  simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hin2
  have : ts[t₂] + 1 < ts[t₂] := by simpa [Fin.lt_def] using hin2.2
  omega

def boolInv : List Bool → ℕ
  | [] => 0
  | true :: xs => boolInv xs
  | false :: xs => xs.count true + boolInv xs

lemma boolInv_zero_eq_replicate (l : List Bool) (h : boolInv l = 0) :
    l = List.replicate (l.count true) true ++ List.replicate (l.count false) false := by
  induction l with
  | nil => simp
  | cons b xs ih =>
    cases b
    · simp only [boolInv] at h
      have hct : xs.count true = 0 := by omega
      have hinv : boolInv xs = 0 := by omega
      have hxs := ih hinv
      rw [hct, List.replicate_zero, List.nil_append] at hxs
      have hct2 : (false :: xs).count true = 0 := by simp [hct]
      have hcf2 : (false :: xs).count false = xs.count false + 1 := by simp
      rw [hct2, hcf2, List.replicate_zero, List.nil_append, List.replicate_succ]
      congr 1
    · simp only [boolInv] at h
      have hxs := ih h
      have hct2 : (true :: xs).count true = xs.count true + 1 := by simp
      have hcf2 : (true :: xs).count false = xs.count false := by simp
      rw [hct2, hcf2, List.replicate_succ, List.cons_append]
      congr 1

lemma exists_adj_false_true (l : List Bool) (h : 0 < boolInv l) :
    ∃ a b : List Bool, l = a ++ [false, true] ++ b := by
  induction l with
  | nil => simp [boolInv] at h
  | cons x xs ih =>
    cases x
    · simp only [boolInv] at h
      by_cases hct : 0 < xs.count true
      · cases xs with
        | nil => simp at hct
        | cons y ys =>
          cases y
          · have hct_ys : 0 < ys.count true := by simpa using hct
            have hinv_ys : 0 < boolInv (false :: ys) := by rw [boolInv]; omega
            obtain ⟨a, b, hab⟩ := ih hinv_ys
            exact ⟨false :: a, b, by simpa [List.cons_append] using congrArg (false :: ·) hab⟩
          · exact ⟨[], ys, by simp⟩
      · have hinv : 0 < boolInv xs := by omega
        obtain ⟨a, b, hab⟩ := ih hinv
        exact ⟨false :: a, b, by simpa [List.cons_append] using congrArg (false :: ·) hab⟩
    · simp only [boolInv] at h
      obtain ⟨a, b, hab⟩ := ih h
      exact ⟨true :: a, b, by simpa [List.cons_append] using congrArg (true :: ·) hab⟩

lemma boolInv_swap (a b : List Bool) :
    boolInv (a ++ [true, false] ++ b) + 1 = boolInv (a ++ [false, true] ++ b) := by
  induction a with
  | nil =>
    simp [boolInv]
    omega
  | cons x xs ih =>
    cases x
    · simp only [List.cons_append, boolInv]
      have hcnt : (xs ++ [true, false] ++ b).count true = (xs ++ [false, true] ++ b).count true := by
        simp [List.count_append]
      omega
    · simp only [List.cons_append, boolInv]
      exact ih

def libTerm (l : List Bool) (p : ℕ) : ℕ :=
  if h : p < l.length then
    min (1 + (l.take p).count l[p]) ((l.drop (p + 1)).count (!l[p]))
  else 0

lemma libTerm_swap_sum (a b : List Bool) (k : ℕ)
    (ht : (a ++ [false, true] ++ b).count true = k)
    (hf : (a ++ [false, true] ++ b).count false = k) :
    ∑ p ∈ Finset.range (a ++ [false, true] ++ b).length, libTerm (a ++ [false, true] ++ b) p =
      ∑ p ∈ Finset.range (a ++ [true, false] ++ b).length, libTerm (a ++ [true, false] ++ b) p := by
  set l₁ := a ++ [false, true] ++ b
  set l₂ := a ++ [true, false] ++ b
  have hlen : l₁.length = l₂.length := by simp [l₁, l₂]
  rw [← hlen]
  have hlen_eq : l₁.length = a.length + 2 + b.length := by simp [l₁]; omega
  have h1 : ∀ p, p < a.length → libTerm l₁ p = libTerm l₂ p := by
    intro p hp
    have hp1 : p < l₁.length := by omega
    have hp2 : p < l₂.length := by omega
    simp only [libTerm, hp1, hp2, dite_eq_left]
    have htake1 : l₁.take p = a.take p := by
      simp [l₁, List.append_assoc, List.take_append_of_le_length hp.le]
    have htake2 : l₂.take p = a.take p := by
      simp [l₂, List.append_assoc, List.take_append_of_le_length hp.le]
    have hget1 : l₁[p] = a[p] := by
      simp [l₁, List.append_assoc, List.getElem_append_left hp]
    have hget2 : l₂[p] = a[p] := by
      simp [l₂, List.append_assoc, List.getElem_append_left hp]
    have hdrop1 : l₁.drop (p + 1) = a.drop (p + 1) ++ ([false, true] ++ b) := by
      simp [l₁, List.append_assoc, List.drop_append_of_le_length (by omega : p + 1 ≤ a.length)]
    have hdrop2 : l₂.drop (p + 1) = a.drop (p + 1) ++ ([true, false] ++ b) := by
      simp [l₂, List.append_assoc, List.drop_append_of_le_length (by omega : p + 1 ≤ a.length)]
    rw [htake1, htake2, hget1, hget2, hdrop1, hdrop2]
    congr 1
    simp only [List.count_append]
    cases a[p] <;> simp
  have h2 : ∀ p, a.length + 2 ≤ p → p < l₁.length → libTerm l₁ p = libTerm l₂ p := by
    intro p hp hpl
    have hp2 : p < l₂.length := by omega
    simp only [libTerm, hpl, hp2, dite_eq_left]
    have htake1 : l₁.take p = (a ++ [false, true]) ++ b.take (p - (a.length + 2)) := by
      dsimp only [l₁]
      rw [List.take_append, List.take_of_length_le (by simp; omega)]
      simp
    have htake2 : l₂.take p = (a ++ [true, false]) ++ b.take (p - (a.length + 2)) := by
      dsimp only [l₂]
      rw [List.take_append, List.take_of_length_le (by simp; omega)]
      simp
    have hget1 : l₁[p] = b[p - (a.length + 2)]'(by omega) := by
      simp only [l₁]
      rw [List.getElem_append_right (by simp; omega)]
      simp
    have hget2 : l₂[p] = b[p - (a.length + 2)]'(by omega) := by
      simp only [l₂]
      rw [List.getElem_append_right (by simp; omega)]
      simp
    have hdrop1 : l₁.drop (p + 1) = b.drop (p + 1 - (a.length + 2)) := by
      dsimp only [l₁]
      rw [List.drop_append, List.drop_of_length_le (by simp; omega), List.nil_append]
      simp
    have hdrop2 : l₂.drop (p + 1) = b.drop (p + 1 - (a.length + 2)) := by
      dsimp only [l₂]
      rw [List.drop_append, List.drop_of_length_le (by simp; omega), List.nil_append]
      simp
    rw [htake1, htake2, hget1, hget2, hdrop1, hdrop2]
    congr 1
    simp only [List.count_append]
    cases b[p - (a.length + 2)]'(by omega) <;> simp
  have ha0 : a.length < l₁.length := by omega
  have ha1 : a.length + 1 < l₁.length := by omega
  have ha0' : a.length < l₂.length := by omega
  have ha1' : a.length + 1 < l₂.length := by omega
  have hmid : libTerm l₁ a.length + libTerm l₁ (a.length + 1) =
      libTerm l₂ a.length + libTerm l₂ (a.length + 1) := by
    simp only [libTerm, ha0, ha1, ha0', ha1', dite_eq_left]
    have hl1_a0 : l₁[a.length] = false := by
      simp [l₁, List.append_assoc, List.getElem_append_right le_rfl]
    have hl1_a1 : l₁[a.length + 1] = true := by
      simp only [l₁, List.append_assoc]
      rw [List.getElem_append_right (by omega)]
      simp
    have hl2_a0 : l₂[a.length] = true := by
      simp [l₂, List.append_assoc, List.getElem_append_right le_rfl]
    have hl2_a1 : l₂[a.length + 1] = false := by
      simp only [l₂, List.append_assoc]
      rw [List.getElem_append_right (by omega)]
      simp
    have ht1_a0 : l₁.take a.length = a := by simp [l₁, List.append_assoc]
    have ht2_a0 : l₂.take a.length = a := by simp [l₂, List.append_assoc]
    have ht1_a1 : l₁.take (a.length + 1) = a ++ [false] := by
      simp [l₁, List.append_assoc, List.take_append]
    have ht2_a1 : l₂.take (a.length + 1) = a ++ [true] := by
      simp [l₂, List.append_assoc, List.take_append]
    have hd1_a0 : l₁.drop (a.length + 1) = true :: b := by
      simp [l₁, List.append_assoc, List.drop_append]
    have hd2_a0 : l₂.drop (a.length + 1) = false :: b := by
      simp [l₂, List.append_assoc, List.drop_append]
    have hd1_a1 : l₁.drop (a.length + 2) = b := by
      simp [l₁, List.drop_append]
    have hd2_a1 : l₂.drop (a.length + 2) = b := by
      simp [l₂, List.drop_append]
    rw [hl1_a0, hl1_a1, hl2_a0, hl2_a1, ht1_a0, ht2_a0, ht1_a1, ht2_a1,
      hd1_a0, hd2_a0, hd1_a1, hd2_a1]
    have hft : (false == true) = false := rfl
    have htf : (true == false) = false := rfl
    simp only [Bool.not_false, Bool.not_true, List.count_append, List.count_cons, List.count_nil,
      beq_self_eq_true, ↓reduceIte, hft, htf, Bool.false_eq_true, add_zero]
    have htk : a.count true + 1 + b.count true = k := by
      have := ht
      simp only [l₁, List.count_append, List.count_cons, List.count_nil,
        hft, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, add_zero] at this
      omega
    have hfk : a.count false + 1 + b.count false = k := by
      have := hf
      simp only [l₁, List.count_append, List.count_cons, List.count_nil,
        beq_self_eq_true, ↓reduceIte, htf, Bool.false_eq_true, add_zero] at this
      omega
    omega
  have hsplit : ∀ f : ℕ → ℕ,
      ∑ p ∈ Finset.range l₁.length, f p =
        (∑ p ∈ Finset.range a.length, f p) + f a.length + f (a.length + 1) +
          ∑ j ∈ Finset.range b.length, f (a.length + 2 + j) := by
    intro f
    rw [hlen_eq, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [add_zero, add_assoc]
  rw [hsplit (libTerm l₁), hsplit (libTerm l₂)]
  have hs1 : ∑ p ∈ Finset.range a.length, libTerm l₁ p =
      ∑ p ∈ Finset.range a.length, libTerm l₂ p :=
    Finset.sum_congr rfl fun p hp => h1 p (Finset.mem_range.mp hp)
  have hs2 : ∑ j ∈ Finset.range b.length, libTerm l₁ (a.length + 2 + j) =
      ∑ j ∈ Finset.range b.length, libTerm l₂ (a.length + 2 + j) :=
    Finset.sum_congr rfl fun j hj =>
      h2 (a.length + 2 + j) (by omega) (by have := Finset.mem_range.mp hj; omega)
  omega

/-- Liberation-sequence helper: for any `l : List Bool` with `k` `true`s and `k` `false`s,
`∑ p, min (1 + (l.take p).count l[p]) ((l.drop (p + 1)).count (!l[p])) = k * (k + 1) / 2`. -/
lemma liberation_sum (l : List Bool) (k : ℕ) (ht : l.count true = k) (hf : l.count false = k) :
    ∑ p : Fin l.length,
      min (1 + (l.take p.1).count l[p.1]) ((l.drop (p.1 + 1)).count (!l[p.1])) =
      k * (k + 1) / 2 := by
  have hfin : ∑ p : Fin l.length,
      min (1 + (l.take p.1).count l[p.1]) ((l.drop (p.1 + 1)).count (!l[p.1])) =
      ∑ p ∈ Finset.range l.length, libTerm l p := by
    have h1 : ∑ p : Fin l.length,
        min (1 + (l.take p.1).count l[p.1]) ((l.drop (p.1 + 1)).count (!l[p.1])) =
        ∑ p : Fin l.length, libTerm l p.1 :=
      Finset.sum_congr rfl fun p _ => by simp [libTerm, p.2]
    rw [h1, Fin.sum_univ_eq_sum_range (libTerm l)]
  rw [hfin]
  suffices ∀ m (l : List Bool), boolInv l = m → l.count true = k → l.count false = k →
      ∑ p ∈ Finset.range l.length, libTerm l p = k * (k + 1) / 2 from
    this (boolInv l) l rfl ht hf
  intro m
  induction m with
  | zero =>
    intro l hm htl hfl
    have hrep := boolInv_zero_eq_replicate l hm
    rw [htl, hfl] at hrep
    subst hrep
    have hlen : (List.replicate k true ++ List.replicate k false).length = k + k := by simp
    rw [hlen, Finset.sum_range_add]
    have hs1 : ∑ p ∈ Finset.range k, libTerm (List.replicate k true ++ List.replicate k false) p =
        ∑ p ∈ Finset.range k, (p + 1) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpk : p < k := Finset.mem_range.mp hp
      have hpl : p < (List.replicate k true ++ List.replicate k false).length := by simp; omega
      simp only [libTerm, hpl, dite_eq_left]
      have hget : (List.replicate k true ++ List.replicate k false)[p] = true := by
        rw [List.getElem_append_left (by simp; omega)]
        simp
      have htake : ((List.replicate k true ++ List.replicate k false).take p).count true = p := by
        rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
          min_eq_left hpk.le, List.count_replicate]
        simp
      have hdrop : ((List.replicate k true ++ List.replicate k false).drop (p + 1)).count false = k := by
        rw [List.drop_append_of_le_length (by simp; omega)]
        simp [List.count_append, List.count_replicate]
      rw [hget]
      simp only [Bool.not_true]
      rw [htake, hdrop]
      omega
    have hs2 : ∑ j ∈ Finset.range k, libTerm (List.replicate k true ++ List.replicate k false) (k + j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hpl : k + j < (List.replicate k true ++ List.replicate k false).length := by simp; omega
      simp only [libTerm, hpl, dite_eq_left]
      have hget : (List.replicate k true ++ List.replicate k false)[k + j] = false := by
        rw [List.getElem_append_right (by simp)]
        simp
      have hdrop : ((List.replicate k true ++ List.replicate k false).drop (k + j + 1)).count true = 0 := by
        rw [List.drop_append, List.drop_of_length_le (by simp; omega), List.nil_append]
        simp [List.count_replicate]
      rw [hget]
      simp only [Bool.not_false]
      rw [hdrop]
      simp
    rw [hs1, hs2, add_zero]
    have : ∑ p ∈ Finset.range k, (p + 1) = (∑ p ∈ Finset.range k, p) + k := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [this, Finset.sum_range_id]
    cases k with
    | zero => simp
    | succ n =>
      have hmul : (n + 1) * n + 2 * (n + 1) = (n + 1) * (n + 2) := by ring
      calc (n + 1) * (n + 1 - 1) / 2 + (n + 1)
          = (n + 1) * n / 2 + (n + 1) := by simp
        _ = ((n + 1) * n + 2 * (n + 1)) / 2 := by rw [Nat.add_mul_div_left _ _ (by decide)]
        _ = (n + 1) * (n + 2) / 2 := by rw [hmul]
  | succ m ih =>
    intro l hm htl hfl
    obtain ⟨a, b, rfl⟩ := exists_adj_false_true l (by omega)
    rw [libTerm_swap_sum a b k htl hfl]
    have hinv' : boolInv (a ++ [true, false] ++ b) = m := by
      have := boolInv_swap a b
      omega
    have htl' : (a ++ [true, false] ++ b).count true = k := by
      simpa [List.count_append, add_comm, add_left_comm, add_assoc] using htl
    have hfl' : (a ++ [true, false] ++ b).count false = k := by
      simpa [List.count_append, add_comm, add_left_comm, add_assoc] using hfl
    exact ih (a ++ [true, false] ++ b) hinv' htl' hfl'


/-- An element `x : Fin n` is confined at step `t` in `ts` if:
- `x.1 < k` and `x` has not yet swapped at position `k - 1` in `ts.take t`, or
- `n - k ≤ x.1` and `x` has not yet swapped at position `n - k - 1` in `ts.take t`. -/
def isConfinedAt (n k : ℕ) (ts : List ℕ) (t : ℕ) (x : Fin n) : Prop :=
  (x.1 < k ∧ ∀ s (hs : s < min t ts.length),
    have hst : s < ts.length := lt_of_lt_of_le hs (min_le_right _ _)
    ts[s] = k - 1 →
      ∀ hk1 : k - 1 + 1 < n,
        applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s) ⟨k - 1, by omega⟩ ≠ x ∧
        applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s) ⟨k - 1 + 1, hk1⟩ ≠ x) ∨
  (n - k ≤ x.1 ∧ ∀ s (hs : s < min t ts.length),
    have hst : s < ts.length := lt_of_lt_of_le hs (min_le_right _ _)
    ts[s] = n - k - 1 →
      ∀ hnk : n - k - 1 + 1 < n,
        applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s) ⟨n - k - 1, by omega⟩ ≠ x ∧
        applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s) ⟨n - k - 1 + 1, hnk⟩ ≠ x)

instance (n k : ℕ) (ts : List ℕ) (t : ℕ) (x : Fin n) : Decidable (isConfinedAt n k ts t x) := by
  unfold isConfinedAt
  infer_instance

lemma isConfinedAt_mono {n k : ℕ} {ts : List ℕ} {s t : ℕ} (hst : s ≤ t) {x : Fin n}
    (hx : isConfinedAt n k ts t x) : isConfinedAt n k ts s x := by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨h1, fun u hu => h2 u (lt_of_lt_of_le hu (min_le_min_right _ hst))⟩
  · right; exact ⟨h1, fun u hu => h2 u (lt_of_lt_of_le hu (min_le_min_right _ hst))⟩

lemma isConfinedAt_pos_lt {n k : ℕ} (hk : 2 * k < n) (ts : List ℕ) (t : ℕ) (ht : t ≤ ts.length)
    (x : Fin n) (hx : x.1 < k) (hconf : isConfinedAt n k ts t x) :
    ((applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t)).symm x).1 < k := by
  have hcA : ∀ s (hs : s < t), ts[s]'(lt_of_lt_of_le hs ht) = k - 1 →
      ∀ hk1 : k - 1 + 1 < n,
        applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s) ⟨k - 1, by omega⟩ ≠ x ∧
        applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s) ⟨k - 1 + 1, hk1⟩ ≠ x := by
    rcases hconf with ⟨_, h⟩ | ⟨h1, _⟩
    · intro s hs; exact h s (lt_of_lt_of_le hs (le_min le_rfl ht))
    · omega
  clear hconf
  induction t with
  | zero => simp [applySwaps]; exact hx
  | succ t ih =>
    have hconf_t := ih (Nat.le_of_succ_le ht) (fun s hs => hcA s (Nat.lt_succ_of_lt hs))
    rw [list_take_succ_eq_append ts t ht, applySwaps_append, applySwaps, applySwaps]
    set π := applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t)
    set r := ts[t]
    by_cases hr : r + 1 < n
    · have hswap : swapAt n r = Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩ := by simp [swapAt, hr]
      rw [hswap]
      change (Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩ (π.symm x)).1 < k
      by_cases h1 : π.symm x = ⟨r, by omega⟩
      · rw [h1, Equiv.swap_apply_left]
        have hrk : r ≠ k - 1 := by
          intro heq
          have := (hcA t (Nat.lt_succ_self t) heq (by omega)).1
          apply this
          have := congrArg π h1
          simpa [π, Equiv.apply_symm_apply, heq] using this.symm
        have hlt : r < k := by
          have : (π.symm x).1 < k := hconf_t
          rw [h1] at this; simpa using this
        change r + 1 < k; omega
      · by_cases h2 : π.symm x = ⟨r + 1, hr⟩
        · rw [h2, Equiv.swap_apply_right]
          have : (π.symm x).1 < k := hconf_t
          rw [h2] at this
          change r < k; simp only at this; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          exact hconf_t
    · have hswap : swapAt n r = 1 := by simp [swapAt, hr]
      rw [hswap, mul_one]
      exact hconf_t

lemma isConfinedAt_pos_ge {n k : ℕ} (hk : 2 * k < n) (ts : List ℕ) (t : ℕ) (ht : t ≤ ts.length)
    (x : Fin n) (hx : n - k ≤ x.1) (hconf : isConfinedAt n k ts t x) :
    n - k ≤ ((applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t)).symm x).1 := by
  have hcC : ∀ s (hs : s < t), ts[s]'(lt_of_lt_of_le hs ht) = n - k - 1 →
      ∀ hnk : n - k - 1 + 1 < n,
        applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s) ⟨n - k - 1, by omega⟩ ≠ x ∧
        applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s) ⟨n - k - 1 + 1, hnk⟩ ≠ x := by
    rcases hconf with ⟨h1, _⟩ | ⟨_, h⟩
    · omega
    · intro s hs; exact h s (lt_of_lt_of_le hs (le_min le_rfl ht))
  clear hconf
  induction t with
  | zero => change n - k ≤ x.1; exact hx
  | succ t ih =>
    have hconf_t := ih (Nat.le_of_succ_le ht) (fun s hs => hcC s (Nat.lt_succ_of_lt hs))
    rw [list_take_succ_eq_append ts t ht, applySwaps_append, applySwaps, applySwaps]
    set π := applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t)
    set r := ts[t]
    by_cases hr : r + 1 < n
    · have hswap : swapAt n r = Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩ := by simp [swapAt, hr]
      rw [hswap]
      change n - k ≤ (Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩ (π.symm x)).1
      by_cases h1 : π.symm x = ⟨r, by omega⟩
      · rw [h1, Equiv.swap_apply_left]
        have : n - k ≤ (π.symm x).1 := hconf_t
        rw [h1] at this
        change n - k ≤ r + 1; simp only at this; omega
      · by_cases h2 : π.symm x = ⟨r + 1, hr⟩
        · rw [h2, Equiv.swap_apply_right]
          have hrnk : r ≠ n - k - 1 := by
            intro heq
            have := (hcC t (Nat.lt_succ_self t) heq (by omega)).2
            apply this
            have := congrArg π h2
            simpa [π, Equiv.apply_symm_apply, heq] using this.symm
          have hge : n - k ≤ r + 1 := by
            have : n - k ≤ (π.symm x).1 := hconf_t
            rw [h2] at this; simpa using this
          change n - k ≤ r; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          exact hconf_t
    · have hswap : swapAt n r = 1 := by simp [swapAt, hr]
      rw [hswap, mul_one]
      exact hconf_t

def isConfinedSwap (n k : ℕ) (ts : List ℕ) (t : ℕ) : Bool :=
  if ht : t < ts.length then
    let r := ts[t]
    if hr : r + 1 < n then
      let π := applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t)
      decide (isConfinedAt n k ts t (π ⟨r, by omega⟩) ∧
        isConfinedAt n k ts t (π ⟨r + 1, hr⟩))
    else false
  else false

def confinedCount (n k : ℕ) (ts : List ℕ) : ℕ :=
  (Finset.univ.filter fun t : Fin ts.length => isConfinedSwap n k ts t.1).card

lemma applySwaps_left_mul {n : ℕ} (σ π : Equiv.Perm (Fin n)) (rs : List ℕ) :
    applySwaps (σ * π) rs = σ * applySwaps π rs := by
  induction rs generalizing π with
  | nil => rfl
  | cons r rs ih =>
    simp only [applySwaps, mul_assoc]
    exact ih (π * swapAt n r)

lemma swap_mul_eq_mul_swap {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    Equiv.swap (π i) (π j) * π = π * Equiv.swap i j := by
  ext x
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2 <;> simp_all

lemma revPerm_conj_swap {n : ℕ} (u v : Fin n) (huv : v.1 = u.1 + 1) :
    Equiv.swap u v * revPerm n * swapAt n (n - 2 - u.1) = revPerm n := by
  have hr : n - 2 - u.1 + 1 < n := by omega
  have hswap : swapAt n (n - 2 - u.1) = Equiv.swap ⟨n - 2 - u.1, by omega⟩ ⟨n - 2 - u.1 + 1, hr⟩ := by
    simp [swapAt, hr]
  rw [hswap]
  have hu : revPerm n ⟨n - 2 - u.1 + 1, hr⟩ = u := by
    ext; simp [revPerm, Fin.val_rev]; omega
  have hv : revPerm n ⟨n - 2 - u.1, by omega⟩ = v := by
    ext; simp [revPerm, Fin.val_rev]; omega
  have hsw : Equiv.swap u v =
      Equiv.swap (revPerm n ⟨n - 2 - u.1, by omega⟩) (revPerm n ⟨n - 2 - u.1 + 1, hr⟩) := by
    rw [hu, hv, Equiv.swap_comm]
  rw [hsw, swap_mul_eq_mul_swap (revPerm n), mul_assoc, Equiv.swap_mul_self, mul_one]

lemma mem_invSet_iff_swapped (n : ℕ) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (t : ℕ) (ht : t ≤ ts.length) (a b : Fin n) :
    (a, b) ∈ invSet (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t)) →
    ∃ s < t, ∃ hs : s < ts.length, ∃ hr : ts[s] + 1 < n,
      applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s) ⟨ts[s], by omega⟩ = a ∧
      applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s) ⟨ts[s] + 1, hr⟩ = b := by
  induction t with
  | zero => simp [applySwaps, invSet_one]
  | succ t ih =>
    intro hab
    obtain ⟨hr, _, heq⟩ := invSet_step_lt n ts hend hlen t ht
    rw [heq, Finset.mem_insert] at hab
    rcases hab with h | h
    · exact ⟨t, Nat.lt_succ_self t, ht, hr, (Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
    · obtain ⟨s, hst, hs, hrs, ha, hb⟩ := ih (Nat.le_of_succ_le ht) h
      exact ⟨s, Nat.lt_succ_of_lt hst, hs, hrs, ha, hb⟩

lemma confined_first_adj (n k : ℕ) (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (s : ℕ) (hs : s < ts.length) (hconf_s : isConfinedSwap n k ts s = true)
    (hmin : ∀ t < s, isConfinedSwap n k ts t = false) :
    have hr : ts[s] + 1 < n := by
      simp only [isConfinedSwap, hs, dite_eq_left] at hconf_s
      split_ifs at hconf_s with hr; exact hr
    let π := applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s)
    let u := π ⟨ts[s], by omega⟩
    let v := π ⟨ts[s] + 1, hr⟩
    v.1 = u.1 + 1 ∧ ((u.1 < k ∧ v.1 < k) ∨ (n - k ≤ u.1 ∧ n - k ≤ v.1)) := by
  have hr : ts[s] + 1 < n := by
    simp only [isConfinedSwap, hs, dite_eq_left] at hconf_s
    split_ifs at hconf_s with hr; exact hr
  dsimp only
  set π := applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s)
  set r := ts[s]
  set u := π ⟨r, by omega⟩
  set v := π ⟨r + 1, hr⟩
  have hconf_uv : isConfinedAt n k ts s u ∧ isConfinedAt n k ts s v := by
    simp only [isConfinedSwap, hs, dite_eq_left] at hconf_s
    split_ifs at hconf_s with hr'
    · simpa [decide_eq_true_eq] using hconf_s
    · exact absurd hr hr'
  obtain ⟨_, huv_lt, _⟩ := invSet_step_lt n ts hend hlen s hs
  have huv_lt' : u < v := huv_lt
  have hsame : (u.1 < k ∧ v.1 < k) ∨ (n - k ≤ u.1 ∧ n - k ≤ v.1) := by
    rcases hconf_uv.1 with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;> rcases hconf_uv.2 with ⟨hv1, _⟩ | ⟨hv1, _⟩
    · exact Or.inl ⟨hu1, hv1⟩
    · have hpu := isConfinedAt_pos_lt hk ts s hs.le u hu1 hconf_uv.1
      have hpv := isConfinedAt_pos_ge hk ts s hs.le v hv1 hconf_uv.2
      simp only [π, u, v, Equiv.symm_apply_apply, Fin.val_mk] at hpu hpv
      omega
    · have : u.1 < v.1 := huv_lt'; omega
    · exact Or.inr ⟨hu1, hv1⟩
  refine ⟨?_, hsame⟩
  by_contra hadj
  have huxv : u.1 + 1 < v.1 := by
    have : u.1 < v.1 := huv_lt'
    omega
  let x : Fin n := ⟨u.1 + 1, by omega⟩
  have hux : u < x := by simp [Fin.lt_def, x]
  have hxv : x < v := by simp [Fin.lt_def, x]; omega
  have hne_r : π.symm x ≠ ⟨r, by omega⟩ := by
    intro h; have := congrArg π h; simp only [π, Equiv.apply_symm_apply] at this
    exact hux.ne this.symm
  have hne_r1 : π.symm x ≠ ⟨r + 1, hr⟩ := by
    intro h; have := congrArg π h; simp only [π, Equiv.apply_symm_apply] at this
    exact hxv.ne this
  have hord : (π.symm x).1 < r ∨ r + 1 < (π.symm x).1 := by
    have h1 : (π.symm x).1 ≠ r := fun h => hne_r (Fin.ext h)
    have h2 : (π.symm x).1 ≠ r + 1 := fun h => hne_r1 (Fin.ext h)
    omega
  rcases hsame with ⟨hu_k, hv_k⟩ | ⟨hu_nk, hv_nk⟩
  · have hx_k : x.1 < k := by simp [x]; omega
    rcases hord with hxr | hxr
    · have hux_inv : (u, x) ∈ invSet π := by
        simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        exact ⟨hux, by simpa [π, u, Equiv.symm_apply_apply] using hxr⟩
      obtain ⟨t, hts, ht_len, hrt, htu, htx⟩ :=
        mem_invSet_iff_swapped n ts hend hlen s hs.le u x hux_inv
      have hconf_t_u : isConfinedAt n k ts t u := isConfinedAt_mono hts.le hconf_uv.1
      have hnot_x : ¬isConfinedAt n k ts t x := by
        intro hconf_t_x
        have hcs : isConfinedSwap n k ts t = true := by
          simp only [isConfinedSwap, ht_len, hrt, dite_eq_left, decide_eq_true_eq]
          rw [htu, htx]; exact ⟨hconf_t_u, hconf_t_x⟩
        have := hmin t hts
        simp [hcs] at this
      have hlib : ∃ t' < t, ∃ ht' : t' < ts.length, ts[t'] = k - 1 ∧
          ∀ hk1 : k - 1 + 1 < n,
            applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t') ⟨k - 1, by omega⟩ = x ∨
            applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t') ⟨k - 1 + 1, hk1⟩ = x := by
        by_contra hnone
        push Not at hnone
        apply hnot_x
        left
        refine ⟨hx_k, fun t' ht' heq hk1 => ?_⟩
        have ht't : t' < t := lt_of_lt_of_le ht' (min_le_left _ _)
        exact (hnone t' ht't (lt_of_lt_of_le ht' (min_le_right _ _)) heq).2
      obtain ⟨t', ht't, ht'len, heq_k1, hpos_x⟩ := hlib
      have hconf_t'_v : isConfinedAt n k ts t' v := isConfinedAt_mono (by omega) hconf_uv.2
      have hpv := isConfinedAt_pos_lt hk ts t' ht'len.le v hv_k hconf_t'_v
      have hxv_inv : (x, v) ∈ invSet (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')) := by
        simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hxv, ?_⟩
        rcases hpos_x (by omega) with hx_eq | hx_eq
        · have hne : (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')).symm v ≠ ⟨k - 1, by omega⟩ := by
            intro h; have := congrArg (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')) h
            simp only [Equiv.apply_symm_apply, hx_eq] at this
            exact hxv.ne this.symm
          have hne_val : ((applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')).symm v).1 ≠ k - 1 :=
            fun h => hne (Fin.ext h)
          have hx_symm : ((applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')).symm x).1 = k - 1 := by
            rw [← hx_eq, Equiv.symm_apply_apply]
          rw [Fin.lt_def, hx_symm]; omega
        · have hx_symm : ((applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')).symm x).1 = k - 1 + 1 := by
            rw [← hx_eq, Equiv.symm_apply_apply]
          rw [Fin.lt_def, hx_symm]; omega
      have hxv_s : (x, v) ∈ invSet π :=
        invSet_take_mono n ts hend hlen (by omega : t' ≤ s) hs.le hxv_inv
      simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hxv_s
      have : r + 1 < (π.symm x).1 := by simpa [π, v, Equiv.symm_apply_apply] using hxv_s.2
      omega
    · have hxv_inv : (x, v) ∈ invSet π := by
        simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        exact ⟨hxv, by simpa [π, v, Equiv.symm_apply_apply] using hxr⟩
      obtain ⟨t, hts, ht_len, hrt, htx, htv⟩ :=
        mem_invSet_iff_swapped n ts hend hlen s hs.le x v hxv_inv
      have hconf_t_v : isConfinedAt n k ts t v := isConfinedAt_mono hts.le hconf_uv.2
      have hnot_x : ¬isConfinedAt n k ts t x := by
        intro hconf_t_x
        have hcs : isConfinedSwap n k ts t = true := by
          simp only [isConfinedSwap, ht_len, hrt, dite_eq_left, decide_eq_true_eq]
          rw [htx, htv]; exact ⟨hconf_t_x, hconf_t_v⟩
        have := hmin t hts
        simp [hcs] at this
      have hlib : ∃ t' < t, ∃ ht' : t' < ts.length, ts[t'] = k - 1 ∧
          ∀ hk1 : k - 1 + 1 < n,
            applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t') ⟨k - 1, by omega⟩ = x ∨
            applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t') ⟨k - 1 + 1, hk1⟩ = x := by
        by_contra hnone
        push Not at hnone
        apply hnot_x
        left
        refine ⟨hx_k, fun t' ht' heq hk1 => ?_⟩
        have ht't : t' < t := lt_of_lt_of_le ht' (min_le_left _ _)
        exact (hnone t' ht't (lt_of_lt_of_le ht' (min_le_right _ _)) heq).2
      obtain ⟨t', ht't, ht'len, heq_k1, hpos_x⟩ := hlib
      have hconf_t'_v : isConfinedAt n k ts t' v := isConfinedAt_mono (by omega) hconf_uv.2
      have hpv := isConfinedAt_pos_lt hk ts t' ht'len.le v hv_k hconf_t'_v
      have hxv_inv' : (x, v) ∈ invSet (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')) := by
        simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hxv, ?_⟩
        rcases hpos_x (by omega) with hx_eq | hx_eq
        · have hne : (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')).symm v ≠ ⟨k - 1, by omega⟩ := by
            intro h; have := congrArg (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')) h
            simp only [Equiv.apply_symm_apply, hx_eq] at this
            exact hxv.ne this.symm
          have hne_val : ((applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')).symm v).1 ≠ k - 1 :=
            fun h => hne (Fin.ext h)
          have hx_symm : ((applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')).symm x).1 = k - 1 := by
            rw [← hx_eq, Equiv.symm_apply_apply]
          rw [Fin.lt_def, hx_symm]; omega
        · have hx_symm : ((applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')).symm x).1 = k - 1 + 1 := by
            rw [← hx_eq, Equiv.symm_apply_apply]
          rw [Fin.lt_def, hx_symm]; omega
      have hxv_t : (x, v) ∈ invSet (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t)) :=
        invSet_take_mono n ts hend hlen ht't.le ht_len.le hxv_inv'
      simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hxv_t
      have h1 : ((applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t)).symm v).1 = ts[t] + 1 := by
        rw [← htv, Equiv.symm_apply_apply]
      have h2 : ((applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t)).symm x).1 = ts[t] := by
        rw [← htx, Equiv.symm_apply_apply]
      omega
  · have hx_nk : n - k ≤ x.1 := by simp [x]; omega
    rcases hord with hxr | hxr
    · have hux_inv : (u, x) ∈ invSet π := by
        simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        exact ⟨hux, by simpa [π, u, Equiv.symm_apply_apply] using hxr⟩
      obtain ⟨t, hts, ht_len, hrt, htu, htx⟩ :=
        mem_invSet_iff_swapped n ts hend hlen s hs.le u x hux_inv
      have hconf_t_u : isConfinedAt n k ts t u := isConfinedAt_mono hts.le hconf_uv.1
      have hnot_x : ¬isConfinedAt n k ts t x := by
        intro hconf_t_x
        have hcs : isConfinedSwap n k ts t = true := by
          simp only [isConfinedSwap, ht_len, hrt, dite_eq_left, decide_eq_true_eq]
          rw [htu, htx]; exact ⟨hconf_t_u, hconf_t_x⟩
        have := hmin t hts
        simp [hcs] at this
      have hlib : ∃ t' < t, ∃ ht' : t' < ts.length, ts[t'] = n - k - 1 ∧
          ∀ hnk : n - k - 1 + 1 < n,
            applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t') ⟨n - k - 1, by omega⟩ = x ∨
            applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t') ⟨n - k - 1 + 1, hnk⟩ = x := by
        by_contra hnone
        push Not at hnone
        apply hnot_x
        right
        refine ⟨hx_nk, fun t' ht' heq hnk => ?_⟩
        have ht't : t' < t := lt_of_lt_of_le ht' (min_le_left _ _)
        exact (hnone t' ht't (lt_of_lt_of_le ht' (min_le_right _ _)) heq).2
      obtain ⟨t', ht't, ht'len, heq_nk, hpos_x⟩ := hlib
      have hconf_t'_u : isConfinedAt n k ts t' u := isConfinedAt_mono (by omega) hconf_uv.1
      have hpu := isConfinedAt_pos_ge hk ts t' ht'len.le u hu_nk hconf_t'_u
      have hux_inv' : (u, x) ∈ invSet (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')) := by
        simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hux, ?_⟩
        rcases hpos_x (by omega) with hx_eq | hx_eq
        · have hx_symm : ((applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')).symm x).1 = n - k - 1 := by
            rw [← hx_eq, Equiv.symm_apply_apply]
          rw [Fin.lt_def, hx_symm]; omega
        · have hne : (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')).symm u ≠ ⟨n - k - 1 + 1, by omega⟩ := by
            intro h; have := congrArg (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')) h
            simp only [Equiv.apply_symm_apply, hx_eq] at this
            exact hux.ne this
          have hne_val : ((applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')).symm u).1 ≠ n - k - 1 + 1 :=
            fun h => hne (Fin.ext h)
          have hx_symm : ((applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')).symm x).1 = n - k - 1 + 1 := by
            rw [← hx_eq, Equiv.symm_apply_apply]
          rw [Fin.lt_def, hx_symm]; omega
      have hux_t : (u, x) ∈ invSet (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t)) :=
        invSet_take_mono n ts hend hlen ht't.le ht_len.le hux_inv'
      simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hux_t
      have h1 : ((applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t)).symm x).1 = ts[t] + 1 := by
        rw [← htx, Equiv.symm_apply_apply]
      have h2 : ((applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t)).symm u).1 = ts[t] := by
        rw [← htu, Equiv.symm_apply_apply]
      omega
    · have hxv_inv : (x, v) ∈ invSet π := by
        simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        exact ⟨hxv, by simpa [π, v, Equiv.symm_apply_apply] using hxr⟩
      obtain ⟨t, hts, ht_len, hrt, htx, htv⟩ :=
        mem_invSet_iff_swapped n ts hend hlen s hs.le x v hxv_inv
      have hconf_t_v : isConfinedAt n k ts t v := isConfinedAt_mono hts.le hconf_uv.2
      have hnot_x : ¬isConfinedAt n k ts t x := by
        intro hconf_t_x
        have hcs : isConfinedSwap n k ts t = true := by
          simp only [isConfinedSwap, ht_len, hrt, dite_eq_left, decide_eq_true_eq]
          rw [htx, htv]; exact ⟨hconf_t_x, hconf_t_v⟩
        have := hmin t hts
        simp [hcs] at this
      have hlib : ∃ t' < t, ∃ ht' : t' < ts.length, ts[t'] = n - k - 1 ∧
          ∀ hnk : n - k - 1 + 1 < n,
            applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t') ⟨n - k - 1, by omega⟩ = x ∨
            applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t') ⟨n - k - 1 + 1, hnk⟩ = x := by
        by_contra hnone
        push Not at hnone
        apply hnot_x
        right
        refine ⟨hx_nk, fun t' ht' heq hnk => ?_⟩
        have ht't : t' < t := lt_of_lt_of_le ht' (min_le_left _ _)
        exact (hnone t' ht't (lt_of_lt_of_le ht' (min_le_right _ _)) heq).2
      obtain ⟨t', ht't, ht'len, heq_nk, hpos_x⟩ := hlib
      have hconf_t'_u : isConfinedAt n k ts t' u := isConfinedAt_mono (by omega) hconf_uv.1
      have hpu := isConfinedAt_pos_ge hk ts t' ht'len.le u hu_nk hconf_t'_u
      have hux_inv' : (u, x) ∈ invSet (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')) := by
        simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hux, ?_⟩
        rcases hpos_x (by omega) with hx_eq | hx_eq
        · have hx_symm : ((applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')).symm x).1 = n - k - 1 := by
            rw [← hx_eq, Equiv.symm_apply_apply]
          rw [Fin.lt_def, hx_symm]; omega
        · have hne : (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')).symm u ≠ ⟨n - k - 1 + 1, by omega⟩ := by
            intro h; have := congrArg (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')) h
            simp only [Equiv.apply_symm_apply, hx_eq] at this
            exact hux.ne this
          have hne_val : ((applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')).symm u).1 ≠ n - k - 1 + 1 :=
            fun h => hne (Fin.ext h)
          have hx_symm : ((applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t')).symm x).1 = n - k - 1 + 1 := by
            rw [← hx_eq, Equiv.symm_apply_apply]
          rw [Fin.lt_def, hx_symm]; omega
      have hux_s : (u, x) ∈ invSet π :=
        invSet_take_mono n ts hend hlen (by omega : t' ≤ s) hs.le hux_inv'
      simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hux_s
      have : (π.symm x).1 < r := by simpa [π, u, Equiv.symm_apply_apply] using hux_s.2
      omega

/-- Eliminating one confined swap preserves `ts.length`, `applySwaps 1 ts = revPerm n`,
`criticalCount n k ts`, and strictly decreases `confinedCount n k ts`. -/
lemma swap_eq_iff_eq_swap {α : Type*} [DecidableEq α] (u v x y : α) :
    Equiv.swap u v x = y ↔ x = Equiv.swap u v y := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> constructor <;> intro h <;> subst_vars <;> simp_all

lemma elimConfined_step (n k : ℕ) (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (hpos : 0 < confinedCount n k ts) :
    ∃ ts' : List ℕ,
      applySwaps (1 : Equiv.Perm (Fin n)) ts' = revPerm n ∧
      ts'.length = n * (n - 1) / 2 ∧
      criticalCount n k ts' = criticalCount n k ts ∧
      confinedCount n k ts' < confinedCount n k ts := by
  let S := Finset.univ.filter fun t : Fin ts.length => isConfinedSwap n k ts t.1
  have hS_ne : S.Nonempty := Finset.card_pos.mp hpos
  let sFin := S.min' hS_ne
  have hs_mem : sFin ∈ S := Finset.min'_mem S hS_ne
  let s := sFin.1
  have hs : s < ts.length := sFin.2
  have hconf_s : isConfinedSwap n k ts s = true := (Finset.mem_filter.mp hs_mem).2
  have hmin : ∀ t < s, isConfinedSwap n k ts t = false := by
    intro t hts
    by_contra hne
    have htrue : isConfinedSwap n k ts t = true := by cases h : isConfinedSwap n k ts t <;> simp_all
    have hmem : (⟨t, lt_trans hts hs⟩ : Fin ts.length) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩
    have hle := Finset.min'_le S _ hmem
    change s ≤ t at hle
    omega
  have hr : ts[s] + 1 < n := by
    simp only [isConfinedSwap, hs, dite_eq_left] at hconf_s
    split_ifs at hconf_s with hr'; exact hr'
  set π := applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s)
  set r := ts[s]
  set u := π ⟨r, by omega⟩
  set v := π ⟨r + 1, hr⟩
  obtain ⟨huv_adj, hsame⟩ := confined_first_adj n k hk ts hend hlen s hs hconf_s hmin
  have hconf_uv : isConfinedAt n k ts s u ∧ isConfinedAt n k ts s v := by
    simp only [isConfinedSwap, hs, dite_eq_left] at hconf_s
    split_ifs at hconf_s with hr'
    · simpa [decide_eq_true_eq] using hconf_s
    · exact absurd hr hr'
  have hr_bounds : r + 1 < k ∨ n - k ≤ r := by
    rcases hsame with ⟨hu_k, hv_k⟩ | ⟨hu_nk, hv_nk⟩
    · left
      have hpu := isConfinedAt_pos_lt hk ts s hs.le u hu_k hconf_uv.1
      have hpv := isConfinedAt_pos_lt hk ts s hs.le v hv_k hconf_uv.2
      simp only [π, u, v, Equiv.symm_apply_apply] at hpu hpv
      exact hpv
    · right
      have hpu := isConfinedAt_pos_ge hk ts s hs.le u hu_nk hconf_uv.1
      have hpv := isConfinedAt_pos_ge hk ts s hs.le v hv_nk hconf_uv.2
      simp only [π, u, v, Equiv.symm_apply_apply] at hpu hpv
      exact hpu
  let r_end := n - 2 - u.1
  let ts' := ts.take s ++ ts.drop (s + 1) ++ [r_end]
  refine ⟨ts', ?_, ?_, ?_, ?_⟩
  · -- applySwaps 1 ts' = revPerm n
    have hsplit_ts : ts = ts.take s ++ [r] ++ ts.drop (s + 1) := by
      have h1 : ts.take (s + 1) = ts.take s ++ [r] := list_take_succ_eq_append ts s hs
      rw [← h1, List.take_append_drop]
    have hstep : π * swapAt n r = Equiv.swap u v * π := by
      have hswap : swapAt n r = Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩ := by simp [swapAt, hr]
      rw [hswap, ← swap_mul_eq_mul_swap π]
    have hend' : Equiv.swap u v * applySwaps π (ts.drop (s + 1)) = revPerm n := by
      calc Equiv.swap u v * applySwaps π (ts.drop (s + 1))
          = applySwaps (Equiv.swap u v * π) (ts.drop (s + 1)) := (applySwaps_left_mul _ _ _).symm
        _ = applySwaps (π * swapAt n r) (ts.drop (s + 1)) := by rw [hstep]
        _ = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s ++ [r] ++ ts.drop (s + 1)) := by
          rw [applySwaps_append, applySwaps_append, applySwaps, applySwaps]
        _ = applySwaps (1 : Equiv.Perm (Fin n)) ts := by rw [← hsplit_ts]
        _ = revPerm n := hend
    have hswap_sq : applySwaps π (ts.drop (s + 1)) = Equiv.swap u v * revPerm n := by
      rw [← hend', ← mul_assoc, Equiv.swap_mul_self, one_mul]
    rw [show ts' = ts.take s ++ ts.drop (s + 1) ++ [r_end] from rfl]
    rw [applySwaps_append, applySwaps_append, hswap_sq, applySwaps, applySwaps]
    exact revPerm_conj_swap u v huv_adj
  · -- ts'.length = n * (n - 1) / 2
    simp only [ts', List.length_append, List.length_take, List.length_drop, List.length_singleton]
    omega
  · -- criticalCount n k ts' = criticalCount n k ts
    have hv_lt : v.1 < n := v.2
    have huv_adj' : v.1 = u.1 + 1 := huv_adj
    have hsame' : (u.1 < k ∧ v.1 < k) ∨ (n - k ≤ u.1 ∧ n - k ≤ v.1) := hsame
    have hcrit_r : isCritical n k r = true := by
      simp only [isCritical, decide_eq_true_eq]
      omega
    have hcrit_end : isCritical n k r_end = true := by
      simp only [isCritical, decide_eq_true_eq, r_end]
      omega
    have hsplit_ts : ts = ts.take s ++ [r] ++ ts.drop (s + 1) := by
      have h1 : ts.take (s + 1) = ts.take s ++ [r] := list_take_succ_eq_append ts s hs
      rw [← h1, List.take_append_drop]
    conv_rhs => rw [hsplit_ts]
    simp [criticalCount, ts', hcrit_r, hcrit_end]
  · -- confinedCount n k ts' < confinedCount n k ts
    have hts'_len : ts'.length = ts.length := by
      simp only [ts', List.length_append, List.length_take, List.length_drop, List.length_singleton]
      omega
    have h_lt_s : ∀ t < s, ts'.take t = ts.take t := by
      intro t ht
      dsimp only [ts']
      rw [List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take,
        min_eq_left ht.le]
    have h_ge_s : ∀ t, s ≤ t → t < ts.length - 1 →
        Equiv.swap u v * applySwaps (1 : Equiv.Perm (Fin n)) (ts'.take t) =
          applySwaps (1 : Equiv.Perm (Fin n)) (ts.take (t + 1)) := by
      intro t hst ht
      have htake' : ts'.take t = ts.take s ++ (ts.drop (s + 1)).take (t - s) := by
        dsimp only [ts']
        rw [List.take_append_of_le_length (by simp [List.length_drop]; omega),
          List.take_append, List.take_of_length_le (by simp; omega)]
        simp [List.length_take_of_le hs.le]
      have htake : ts.take (t + 1) = ts.take s ++ [r] ++ (ts.drop (s + 1)).take (t - s) := by
        have h1 : ts = ts.take s ++ [r] ++ ts.drop (s + 1) := by
          have h0 : ts.take (s + 1) = ts.take s ++ [r] := list_take_succ_eq_append ts s hs
          rw [← h0, List.take_append_drop]
        conv_lhs => rw [h1]
        have hlen_s : (ts.take s).length = s := List.length_take_of_le hs.le
        rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega), hlen_s]
        have hsub : t + 1 - s = (t - s) + 1 := by omega
        rw [hsub, List.singleton_append, List.take_succ_cons]
        simp [List.append_assoc]
      have hstep : π * swapAt n r = Equiv.swap u v * π := by
        have hswap : swapAt n r = Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩ := by simp [swapAt, hr]
        rw [hswap, ← swap_mul_eq_mul_swap π]
      rw [htake', htake, applySwaps_append, applySwaps_append, applySwaps_append, applySwaps,
        applySwaps, hstep, applySwaps_left_mul]
    have h_get_ge : ∀ t (hst : s ≤ t) (ht : t < ts.length - 1),
        ts'[t]'(by omega) = ts[t + 1]'(by omega) := by
      intro t hst ht
      dsimp only [ts']
      rw [List.getElem_append_left (by simp [List.length_drop]; omega)]
      have hlen_s : (ts.take s).length = s := List.length_take_of_le hs.le
      rw [List.getElem_append_right (by omega)]
      simp only [hlen_s, List.getElem_drop]
      congr 1; omega
    have h_get_lt : ∀ t (ht : t < s), ts'[t]'(by omega) = ts[t]'(by omega) := by
      intro t ht
      dsimp only [ts']
      rw [List.getElem_append_left (by simp [List.length_drop]; omega),
        List.getElem_append_left (by simp; omega), List.getElem_take]
    have h_swap_bounds : ∀ x : Fin n,
        ((Equiv.swap u v x).1 < k ↔ x.1 < k) ∧ (n - k ≤ (Equiv.swap u v x).1 ↔ n - k ≤ x.1) := by
      intro x
      have hu_lt_k : u.1 < k ↔ v.1 < k := by
        rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' : u.1 < k := h1; have h2' : v.1 < k := h2; omega
        · have h1' : n - k ≤ u.1 := h1; have h2' : n - k ≤ v.1 := h2; omega
      have hu_ge_nk : n - k ≤ u.1 ↔ n - k ≤ v.1 := by
        rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' : u.1 < k := h1; have h2' : v.1 < k := h2; omega
        · have h1' : n - k ≤ u.1 := h1; have h2' : n - k ≤ v.1 := h2; omega
      simp only [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · subst h1; exact ⟨hu_lt_k.symm, hu_ge_nk.symm⟩
      · subst h2; exact ⟨hu_lt_k, hu_ge_nk⟩
      · exact ⟨Iff.rfl, Iff.rfl⟩
    have h_conf_lt : ∀ t ≤ s, ∀ x : Fin n, isConfinedAt n k ts' t x ↔ isConfinedAt n k ts t x := by
      intro t hts x
      have hmin_eq : min t ts'.length = min t ts.length := by omega
      simp only [isConfinedAt, hmin_eq]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; refine ⟨h1, fun s' hs' heq hk1 => ?_⟩
        have hs's : s' < s := lt_of_lt_of_le hs' (le_trans (min_le_left _ _) hts)
        have hget := h_get_lt s' hs's
        have h2' := h2 s' hs' (by rw [hget]; exact heq) hk1
        rwa [h_lt_s s' hs's] at h2'
      · right; refine ⟨h1, fun s' hs' heq hnk => ?_⟩
        have hs's : s' < s := lt_of_lt_of_le hs' (le_trans (min_le_left _ _) hts)
        have hget := h_get_lt s' hs's
        have h2' := h2 s' hs' (by rw [hget]; exact heq) hnk
        rwa [h_lt_s s' hs's] at h2'
      · left; refine ⟨h1, fun s' hs' heq hk1 => ?_⟩
        have hs's : s' < s := lt_of_lt_of_le hs' (le_trans (min_le_left _ _) hts)
        have hget := h_get_lt s' hs's
        have h2' := h2 s' hs' (by rw [← hget]; exact heq) hk1
        rwa [← h_lt_s s' hs's] at h2'
      · right; refine ⟨h1, fun s' hs' heq hnk => ?_⟩
        have hs's : s' < s := lt_of_lt_of_le hs' (le_trans (min_le_left _ _) hts)
        have hget := h_get_lt s' hs's
        have h2' := h2 s' hs' (by rw [← hget]; exact heq) hnk
        rwa [← h_lt_s s' hs's] at h2'
    have h_conf_ge : ∀ t, s ≤ t → t ≤ ts.length - 1 → ∀ x : Fin n,
        isConfinedAt n k ts' t (Equiv.swap u v x) ↔ isConfinedAt n k ts (t + 1) x := by
      intro t hst ht x
      have hmin1 : min t ts'.length = t := min_eq_left (by omega)
      have hmin2 : min (t + 1) ts.length = t + 1 := min_eq_left (by omega)
      have h_before_s_A : ∀ s' (hs' : s' < s), ts[s']'(lt_trans hs' hs) = k - 1 →
          ∀ hk1 : k - 1 + 1 < n,
            (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨k - 1, by omega⟩ ≠ Equiv.swap u v x ∧
             applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨k - 1 + 1, hk1⟩ ≠ Equiv.swap u v x) ↔
            (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨k - 1, by omega⟩ ≠ x ∧
             applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨k - 1 + 1, hk1⟩ ≠ x) := by
        intro s' hs' heq hk1
        by_cases hxu : x = u
        · subst hxu; rw [Equiv.swap_apply_left]
          have h1 : ∀ y : Fin n, isConfinedAt n k ts s y →
              y.1 < k →
              applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨k - 1, by omega⟩ ≠ y ∧
              applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨k - 1 + 1, hk1⟩ ≠ y := by
            intro y hy hyk
            rcases hy with ⟨_, h⟩ | ⟨h1, _⟩
            · exact h s' (lt_of_lt_of_le hs' (le_min le_rfl hs.le)) heq hk1
            · omega
          have h2 : ∀ y : Fin n, isConfinedAt n k ts s y → n - k ≤ y.1 →
              applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨k - 1, by omega⟩ ≠ y ∧
              applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨k - 1 + 1, hk1⟩ ≠ y := by
            intro y hy hynk
            have hpy := isConfinedAt_pos_ge hk ts s' (lt_trans hs' hs).le y hynk (isConfinedAt_mono hs'.le hy)
            constructor <;> intro heq' <;>
              (have := congrArg (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s')).symm heq'
               simp only [Equiv.symm_apply_apply] at this
               rw [← this] at hpy; simp only at hpy; omega)
          rcases hsame with ⟨hu_k, hv_k⟩ | ⟨hu_nk, hv_nk⟩
          · exact ⟨fun _ => h1 u hconf_uv.1 hu_k, fun _ => h1 v hconf_uv.2 hv_k⟩
          · exact ⟨fun _ => h2 u hconf_uv.1 hu_nk, fun _ => h2 v hconf_uv.2 hv_nk⟩
        · by_cases hxv : x = v
          · subst hxv; rw [Equiv.swap_apply_right]
            have h1 : ∀ y : Fin n, isConfinedAt n k ts s y → y.1 < k →
                applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨k - 1, by omega⟩ ≠ y ∧
                applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨k - 1 + 1, hk1⟩ ≠ y := by
              intro y hy hyk
              rcases hy with ⟨_, h⟩ | ⟨h1, _⟩
              · exact h s' (lt_of_lt_of_le hs' (le_min le_rfl hs.le)) heq hk1
              · omega
            have h2 : ∀ y : Fin n, isConfinedAt n k ts s y → n - k ≤ y.1 →
                applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨k - 1, by omega⟩ ≠ y ∧
                applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨k - 1 + 1, hk1⟩ ≠ y := by
              intro y hy hynk
              have hpy := isConfinedAt_pos_ge hk ts s' (lt_trans hs' hs).le y hynk (isConfinedAt_mono hs'.le hy)
              constructor <;> intro heq' <;>
                (have := congrArg (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s')).symm heq'
                 simp only [Equiv.symm_apply_apply] at this
                 rw [← this] at hpy; simp only at hpy; omega)
            rcases hsame with ⟨hu_k, hv_k⟩ | ⟨hu_nk, hv_nk⟩
            · exact ⟨fun _ => h1 v hconf_uv.2 hv_k, fun _ => h1 u hconf_uv.1 hu_k⟩
            · exact ⟨fun _ => h2 v hconf_uv.2 hv_nk, fun _ => h2 u hconf_uv.1 hu_nk⟩
          · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
      have h_before_s_C : ∀ s' (hs' : s' < s), ts[s']'(lt_trans hs' hs) = n - k - 1 →
          ∀ hnk : n - k - 1 + 1 < n,
            (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨n - k - 1, by omega⟩ ≠ Equiv.swap u v x ∧
             applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨n - k - 1 + 1, hnk⟩ ≠ Equiv.swap u v x) ↔
            (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨n - k - 1, by omega⟩ ≠ x ∧
             applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨n - k - 1 + 1, hnk⟩ ≠ x) := by
        intro s' hs' heq hnk
        by_cases hxu : x = u
        · subst hxu; rw [Equiv.swap_apply_left]
          have h1 : ∀ y : Fin n, isConfinedAt n k ts s y → y.1 < k →
              applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨n - k - 1, by omega⟩ ≠ y ∧
              applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨n - k - 1 + 1, hnk⟩ ≠ y := by
            intro y hy hyk
            have hpy := isConfinedAt_pos_lt hk ts s' (lt_trans hs' hs).le y hyk (isConfinedAt_mono hs'.le hy)
            constructor <;> intro heq' <;>
              (have := congrArg (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s')).symm heq'
               simp only [Equiv.symm_apply_apply] at this
               rw [← this] at hpy; simp only at hpy; omega)
          have h2 : ∀ y : Fin n, isConfinedAt n k ts s y → n - k ≤ y.1 →
              applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨n - k - 1, by omega⟩ ≠ y ∧
              applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨n - k - 1 + 1, hnk⟩ ≠ y := by
            intro y hy hynk
            rcases hy with ⟨h1, _⟩ | ⟨_, h⟩
            · omega
            · exact h s' (lt_of_lt_of_le hs' (le_min le_rfl hs.le)) heq hnk
          rcases hsame with ⟨hu_k, hv_k⟩ | ⟨hu_nk, hv_nk⟩
          · exact ⟨fun _ => h1 u hconf_uv.1 hu_k, fun _ => h1 v hconf_uv.2 hv_k⟩
          · exact ⟨fun _ => h2 u hconf_uv.1 hu_nk, fun _ => h2 v hconf_uv.2 hv_nk⟩
        · by_cases hxv : x = v
          · subst hxv; rw [Equiv.swap_apply_right]
            have h1 : ∀ y : Fin n, isConfinedAt n k ts s y → y.1 < k →
                applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨n - k - 1, by omega⟩ ≠ y ∧
                applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨n - k - 1 + 1, hnk⟩ ≠ y := by
              intro y hy hyk
              have hpy := isConfinedAt_pos_lt hk ts s' (lt_trans hs' hs).le y hyk (isConfinedAt_mono hs'.le hy)
              constructor <;> intro heq' <;>
                (have := congrArg (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s')).symm heq'
                 simp only [Equiv.symm_apply_apply] at this
                 rw [← this] at hpy; simp only at hpy; omega)
            have h2 : ∀ y : Fin n, isConfinedAt n k ts s y → n - k ≤ y.1 →
                applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨n - k - 1, by omega⟩ ≠ y ∧
                applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s') ⟨n - k - 1 + 1, hnk⟩ ≠ y := by
              intro y hy hynk
              rcases hy with ⟨h1, _⟩ | ⟨_, h⟩
              · omega
              · exact h s' (lt_of_lt_of_le hs' (le_min le_rfl hs.le)) heq hnk
            rcases hsame with ⟨hu_k, hv_k⟩ | ⟨hu_nk, hv_nk⟩
            · exact ⟨fun _ => h1 v hconf_uv.2 hv_k, fun _ => h1 u hconf_uv.1 hu_k⟩
            · exact ⟨fun _ => h2 v hconf_uv.2 hv_nk, fun _ => h2 u hconf_uv.1 hu_nk⟩
          · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
      have h_at_s : r ≠ k - 1 ∧ r ≠ n - k - 1 := by omega
      simp only [isConfinedAt, hmin1, hmin2, (h_swap_bounds x).1, (h_swap_bounds x).2]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; refine ⟨h1, fun s' hs' heq hk1 => ?_⟩
        by_cases hs's : s' < s
        · exact (h_before_s_A s' hs's heq hk1).mp (by
            have := h2 s' (by omega) (by rw [h_get_lt s' hs's]; exact heq) hk1
            rwa [h_lt_s s' hs's] at this)
        · by_cases hs'eq : s' = s
          · subst hs'eq; exact absurd heq h_at_s.1
          · have h2' := h2 (s' - 1) (by omega) (by rw [h_get_ge (s' - 1) (by omega) (by omega)]; simpa [Nat.sub_add_cancel (by omega : 1 ≤ s')] using heq) hk1
            have hs'_eq : s' = s' - 1 + 1 := (Nat.sub_add_cancel (by omega)).symm
            rw [hs'_eq]
            rw [← h_ge_s (s' - 1) (by omega) (by omega)]
            simp only [Equiv.Perm.mul_apply]
            constructor <;> intro h_eq
            · exact h2'.1 ((swap_eq_iff_eq_swap u v _ _).mp h_eq)
            · exact h2'.2 ((swap_eq_iff_eq_swap u v _ _).mp h_eq)
      · right; refine ⟨h1, fun s' hs' heq hnk => ?_⟩
        by_cases hs's : s' < s
        · exact (h_before_s_C s' hs's heq hnk).mp (by
            have := h2 s' (by omega) (by rw [h_get_lt s' hs's]; exact heq) hnk
            rwa [h_lt_s s' hs's] at this)
        · by_cases hs'eq : s' = s
          · subst hs'eq; exact absurd heq h_at_s.2
          · have h2' := h2 (s' - 1) (by omega) (by rw [h_get_ge (s' - 1) (by omega) (by omega)]; simpa [Nat.sub_add_cancel (by omega : 1 ≤ s')] using heq) hnk
            have hs'_eq : s' = s' - 1 + 1 := (Nat.sub_add_cancel (by omega)).symm
            rw [hs'_eq]
            rw [← h_ge_s (s' - 1) (by omega) (by omega)]
            simp only [Equiv.Perm.mul_apply]
            constructor <;> intro h_eq
            · exact h2'.1 ((swap_eq_iff_eq_swap u v _ _).mp h_eq)
            · exact h2'.2 ((swap_eq_iff_eq_swap u v _ _).mp h_eq)
      · left; refine ⟨h1, fun s' hs' heq hk1 => ?_⟩
        by_cases hs's : s' < s
        · rw [h_lt_s s' hs's]
          exact (h_before_s_A s' hs's (by rw [← h_get_lt s' hs's]; exact heq) hk1).mpr
            (h2 s' (by omega) (by rw [← h_get_lt s' hs's]; exact heq) hk1)
        · have h2' := h2 (s' + 1) (by omega) (by rw [← h_get_ge s' (by omega) (by omega)]; exact heq) hk1
          rw [← h_ge_s s' (by omega) (by omega)] at h2'
          simp only [Equiv.Perm.mul_apply] at h2'
          constructor <;> intro h_eq
          · exact h2'.1 ((swap_eq_iff_eq_swap u v _ _).mpr h_eq)
          · exact h2'.2 ((swap_eq_iff_eq_swap u v _ _).mpr h_eq)
      · right; refine ⟨h1, fun s' hs' heq hnk => ?_⟩
        by_cases hs's : s' < s
        · rw [h_lt_s s' hs's]
          exact (h_before_s_C s' hs's (by rw [← h_get_lt s' hs's]; exact heq) hnk).mpr
            (h2 s' (by omega) (by rw [← h_get_lt s' hs's]; exact heq) hnk)
        · have h2' := h2 (s' + 1) (by omega) (by rw [← h_get_ge s' (by omega) (by omega)]; exact heq) hnk
          rw [← h_ge_s s' (by omega) (by omega)] at h2'
          simp only [Equiv.Perm.mul_apply] at h2'
          constructor <;> intro h_eq
          · exact h2'.1 ((swap_eq_iff_eq_swap u v _ _).mpr h_eq)
          · exact h2'.2 ((swap_eq_iff_eq_swap u v _ _).mpr h_eq)
    -- Now show every confined swap in ts' maps injectively to a confined swap in ts \ {s}
    have h_not_conf_lt : ∀ t < s, isConfinedSwap n k ts' t = false := by
      intro t hts
      by_cases ht_len : t < ts'.length
      · have h1 := hmin t hts
        simp only [isConfinedSwap, ht_len, dite_eq_left]
        have ht_len2 : t < ts.length := by omega
        simp only [isConfinedSwap, ht_len2, dite_eq_left] at h1
        have hgt := h_get_lt t hts
        have hgt := h_get_lt t hts
        have hlt := h_lt_s t hts
        split_ifs with hr'
        · simp only [decide_eq_false_iff_not]
          intro ⟨ha, hb⟩
          have hr'' : ts[t] + 1 < n := by omega
          have h1' := hmin t hts
          simp only [isConfinedSwap, ht_len2, hr'', dite_eq_left, decide_eq_false_iff_not] at h1'
          have ha_eq : (applySwaps 1 (ts'.take t)) ⟨ts'[t], Nat.lt_of_succ_lt hr'⟩ = (applySwaps 1 (ts.take t)) ⟨ts[t], Nat.lt_of_succ_lt hr''⟩ := by
            rw [hlt]; exact congrArg _ (Fin.ext hgt)
          have hb_eq : (applySwaps 1 (ts'.take t)) ⟨ts'[t] + 1, hr'⟩ = (applySwaps 1 (ts.take t)) ⟨ts[t] + 1, hr''⟩ := by
            rw [hlt]; exact congrArg _ (Fin.ext (by simp [hgt]))
          have ha' : isConfinedAt n k ts t ((applySwaps 1 (ts.take t)) ⟨ts[t], Nat.lt_of_succ_lt hr''⟩) :=
            (h_conf_lt t hts.le _).mp (ha_eq ▸ ha)
          have hb' : isConfinedAt n k ts t ((applySwaps 1 (ts.take t)) ⟨ts[t] + 1, hr''⟩) :=
            (h_conf_lt t hts.le _).mp (hb_eq ▸ hb)
          exact h1' ⟨ha', hb'⟩
        · rfl
      · simp [isConfinedSwap, ht_len]
    have h_not_conf_end : isConfinedSwap n k ts' (ts.length - 1) = false := by
      have ht_len : ts.length - 1 < ts'.length := by omega
      simp only [isConfinedSwap, ht_len, dite_eq_left]
      have hget_end : ts'[ts.length - 1]'(by omega) = r_end := by
        dsimp only [ts']
        rw [List.getElem_append_right (by simp [List.length_drop]; omega)]
        simp [List.length_take_of_le hs.le, List.length_drop]
      simp only [hget_end]
      have hrend_lt : r_end + 1 < n := by simp [r_end]; omega
      simp only [hrend_lt, dite_eq_left]
      simp only [decide_eq_false_iff_not, not_and]
      have hpi_end : applySwaps (1 : Equiv.Perm (Fin n)) (ts'.take (ts.length - 1)) =
          revPerm n * swapAt n r_end := by
        have h1 : ts' = ts'.take (ts.length - 1) ++ [r_end] := by
          dsimp only [ts']
          have hlen_pre : (ts.take s ++ ts.drop (s + 1)).length = ts.length - 1 := by
            simp [List.length_drop]; omega
          rw [List.take_append_of_le_length hlen_pre.symm.le, List.take_of_length_le hlen_pre.le]
        have hend_ts' : applySwaps (1 : Equiv.Perm (Fin n)) ts' = revPerm n := by
          -- re-use first goal
          have hsplit_ts : ts = ts.take s ++ [r] ++ ts.drop (s + 1) := by
            have h0 : ts.take (s + 1) = ts.take s ++ [r] := list_take_succ_eq_append ts s hs
            rw [← h0, List.take_append_drop]
          have hstep : π * swapAt n r = Equiv.swap u v * π := by
            have hswap : swapAt n r = Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩ := by simp [swapAt, hr]
            rw [hswap, ← swap_mul_eq_mul_swap π]
          have hend' : Equiv.swap u v * applySwaps π (ts.drop (s + 1)) = revPerm n := by
            calc Equiv.swap u v * applySwaps π (ts.drop (s + 1))
                = applySwaps (Equiv.swap u v * π) (ts.drop (s + 1)) := (applySwaps_left_mul _ _ _).symm
              _ = applySwaps (π * swapAt n r) (ts.drop (s + 1)) := by rw [hstep]
              _ = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s ++ [r] ++ ts.drop (s + 1)) := by
                rw [applySwaps_append, applySwaps_append, applySwaps, applySwaps]
              _ = applySwaps (1 : Equiv.Perm (Fin n)) ts := by rw [← hsplit_ts]
              _ = revPerm n := hend
          have hswap_sq : applySwaps π (ts.drop (s + 1)) = Equiv.swap u v * revPerm n := by
            rw [← hend', ← mul_assoc, Equiv.swap_mul_self, one_mul]
          rw [show ts' = ts.take s ++ ts.drop (s + 1) ++ [r_end] from rfl]
          rw [applySwaps_append, applySwaps_append, hswap_sq, applySwaps, applySwaps]
          exact revPerm_conj_swap u v huv_adj
        conv_lhs at hend_ts' => rw [h1]
        rw [applySwaps_append, applySwaps, applySwaps] at hend_ts'
        have hsq : swapAt n r_end * swapAt n r_end = 1 := by
          have : swapAt n r_end = Equiv.swap ⟨r_end, by omega⟩ ⟨r_end + 1, hrend_lt⟩ := by
            simp [swapAt, hrend_lt]
          rw [this, Equiv.swap_mul_self]
        rw [← hend_ts', mul_assoc, hsq, mul_one]
      rw [hpi_end]
      have hswap_at : swapAt n r_end ⟨r_end, by omega⟩ = ⟨r_end + 1, hrend_lt⟩ := by
        simp [swapAt, hrend_lt]
      simp only [Equiv.Perm.mul_apply, hswap_at]
      have hv_lt : v.1 < n := v.2
      have huv_adj' : v.1 = u.1 + 1 := huv_adj
      have hrev_u : revPerm n ⟨r_end + 1, hrend_lt⟩ = u := by
        ext; simp [revPerm, Fin.val_rev, r_end]; omega
      rw [hrev_u]
      intro hconf_u _
      rcases hsame with ⟨hu_k, hv_k⟩ | ⟨hu_nk, hv_nk⟩
      · have hpu := isConfinedAt_pos_lt hk ts' (ts.length - 1) (by omega) u hu_k hconf_u
        have hpos_u : ((applySwaps (1 : Equiv.Perm (Fin n)) (ts'.take (ts.length - 1))).symm u).1 = r_end := by
          have : applySwaps (1 : Equiv.Perm (Fin n)) (ts'.take (ts.length - 1)) ⟨r_end, by omega⟩ = u := by
            rw [hpi_end]; simp [Equiv.Perm.mul_apply, hswap_at, hrev_u]
          rw [← this, Equiv.symm_apply_apply]
        rw [hpos_u] at hpu
        have hu_k' : u.1 < k := hu_k
        simp [r_end] at hpu; omega
      · have hpu := isConfinedAt_pos_ge hk ts' (ts.length - 1) (by omega) u hu_nk hconf_u
        have hpos_u : ((applySwaps (1 : Equiv.Perm (Fin n)) (ts'.take (ts.length - 1))).symm u).1 = r_end := by
          have : applySwaps (1 : Equiv.Perm (Fin n)) (ts'.take (ts.length - 1)) ⟨r_end, by omega⟩ = u := by
            rw [hpi_end]; simp [Equiv.Perm.mul_apply, hswap_at, hrev_u]
          rw [← this, Equiv.symm_apply_apply]
        rw [hpos_u] at hpu
        have hu_nk' : n - k ≤ u.1 := hu_nk
        simp [r_end] at hpu; omega
    have h_conf_ge_swap : ∀ t (hst : s ≤ t) (ht : t < ts.length - 1),
        isConfinedSwap n k ts' t = isConfinedSwap n k ts (t + 1) := by
      intro t hst ht
      have ht1 : t < ts'.length := by omega
      have ht2 : t + 1 < ts.length := by omega
      have hgt : ts'[t]'(by omega) = ts[t + 1]'(by omega) := h_get_ge t hst ht
      simp only [isConfinedSwap, ht1, ht2, dite_eq_left]
      split_ifs with hr1 hr2
      · have hperm := h_ge_s t hst ht
        have h1 : applySwaps (1 : Equiv.Perm (Fin n)) (ts'.take t) ⟨ts'[t], by omega⟩ =
            Equiv.swap u v (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take (t + 1)) ⟨ts[t + 1], by omega⟩) := by
          rw [← hperm, Equiv.Perm.mul_apply, Equiv.swap_apply_self]; exact congrArg (applySwaps (1 : Equiv.Perm (Fin n)) (ts'.take t)) (Fin.ext hgt)
        have h2 : applySwaps (1 : Equiv.Perm (Fin n)) (ts'.take t) ⟨ts'[t] + 1, hr1⟩ =
            Equiv.swap u v (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take (t + 1)) ⟨ts[t + 1] + 1, hr2⟩) := by
          rw [← hperm, Equiv.Perm.mul_apply, Equiv.swap_apply_self]; exact congrArg (applySwaps (1 : Equiv.Perm (Fin n)) (ts'.take t)) (Fin.ext (by simp [hgt]))
        have h_iff :
            (isConfinedAt n k ts' t ((applySwaps 1 (ts'.take t)) ⟨ts'[t], by omega⟩) ∧
             isConfinedAt n k ts' t ((applySwaps 1 (ts'.take t)) ⟨ts'[t] + 1, hr1⟩)) ↔
            (isConfinedAt n k ts (t + 1) ((applySwaps 1 (ts.take (t + 1))) ⟨ts[t + 1], by omega⟩) ∧
             isConfinedAt n k ts (t + 1) ((applySwaps 1 (ts.take (t + 1))) ⟨ts[t + 1] + 1, hr2⟩)) := by
          simp only [h1, h2, h_conf_ge t hst ht.le]
        by_cases hp :
            isConfinedAt n k ts' t ((applySwaps 1 (ts'.take t)) ⟨ts'[t], by omega⟩) ∧
            isConfinedAt n k ts' t ((applySwaps 1 (ts'.take t)) ⟨ts'[t] + 1, hr1⟩)
        · simp [hp, h_iff.mp hp]
        · simp [hp, mt h_iff.mpr hp]
      · exfalso; omega
      · exfalso; omega
      · rfl
    let S' := Finset.univ.filter fun t : Fin ts'.length => isConfinedSwap n k ts' t.1
    change S'.card < S.card
    have h_le : S'.card ≤ (S.erase sFin).card := by
      refine Finset.card_le_card_of_injOn
        (fun t : Fin ts'.length => if h : t.1 + 1 < ts.length then ⟨t.1 + 1, h⟩ else sFin) ?_ ?_
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_erase]
        have hts' : isConfinedSwap n k ts' t.1 = true := (Finset.mem_filter.mp ht).2
        have ht_ge_s : s ≤ t.1 := by
          by_contra hlt
          have := h_not_conf_lt t.1 (not_le.mp hlt)
          simp [this] at hts'
        have ht_lt_end : t.1 < ts.length - 1 := by
          by_contra hge
          have heq : t.1 = ts.length - 1 := by omega
          rw [heq, h_not_conf_end] at hts'
          simp at hts'
        have hlt : t.1 + 1 < ts.length := by omega
        simp only [hlt, dite_eq_left]
        refine ⟨?_, ?_⟩
        · intro heq
          have : t.1 + 1 = s := congrArg Fin.val heq
          omega
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← h_conf_ge_swap t.1 ht_ge_s ht_lt_end]
          exact hts'
      · intro t₁ ht₁ t₂ ht₂ heq
        have hts1 : isConfinedSwap n k ts' t₁.1 = true := (Finset.mem_filter.mp ht₁).2
        have hts2 : isConfinedSwap n k ts' t₂.1 = true := (Finset.mem_filter.mp ht₂).2
        have h1 : t₁.1 < ts.length - 1 := by
          by_contra hge; have he : t₁.1 = ts.length - 1 := by omega
          rw [he, h_not_conf_end] at hts1; simp at hts1
        have h2 : t₂.1 < ts.length - 1 := by
          by_contra hge; have he : t₂.1 = ts.length - 1 := by omega
          rw [he, h_not_conf_end] at hts2; simp at hts2
        have ht1' : t₁.1 + 1 < ts.length := by omega
        have ht2' : t₂.1 + 1 < ts.length := by omega
        simp only [ht1', ht2', dite_eq_left] at heq
        exact Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
    exact lt_of_le_of_lt h_le (Finset.card_erase_lt_of_mem hs_mem)


lemma reduce_to_unconfined (n k : ℕ) (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2) :
    ∃ ts' : List ℕ,
      applySwaps (1 : Equiv.Perm (Fin n)) ts' = revPerm n ∧
      ts'.length = n * (n - 1) / 2 ∧
      criticalCount n k ts' = criticalCount n k ts ∧
      confinedCount n k ts' = 0 := by
  suffices h : ∀ m ts, confinedCount n k ts = m →
      applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n →
      ts.length = n * (n - 1) / 2 →
      ∃ ts' : List ℕ,
        applySwaps (1 : Equiv.Perm (Fin n)) ts' = revPerm n ∧
        ts'.length = n * (n - 1) / 2 ∧
        criticalCount n k ts' = criticalCount n k ts ∧
        confinedCount n k ts' = 0 by
    exact h (confinedCount n k ts) ts rfl hend hlen
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro ts hm hend' hlen'
    by_cases hm0 : m = 0
    · exact ⟨ts, hend', hlen', rfl, hm0 ▸ hm⟩
    · have hpos : 0 < confinedCount n k ts := by omega
      obtain ⟨ts', hend'', hlen'', hcrit, hlt⟩ := elimConfined_step n k hk ts hend' hlen' hpos
      obtain ⟨ts'', hend3, hlen3, hcrit3, hconf3⟩ :=
        ih (confinedCount n k ts') (hm ▸ hlt) ts' rfl hend'' hlen''
      exact ⟨ts'', hend3, hlen3, hcrit3.trans hcrit, hconf3⟩

def posAt {n : ℕ} (ts : List ℕ) (t : ℕ) (x : Fin n) : ℕ :=
  ((applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t)).symm x).1

lemma posAt_zero {n : ℕ} (ts : List ℕ) (x : Fin n) : posAt ts 0 x = x.1 := by
  simp [posAt, applySwaps]; rfl

lemma posAt_len {n : ℕ} (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n) (x : Fin n) :
    posAt ts ts.length x = n - 1 - x.1 := by
  simp [posAt, hend, revPerm_symm_apply, Fin.val_rev]; omega

lemma posAt_step {n : ℕ} (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (t : ℕ) (ht : t < ts.length) (x : Fin n) :
    let π := applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t)
    let r := ts[t]
    ∃ hr : r + 1 < n,
      (x = π ⟨r, by omega⟩ → posAt ts t x = r ∧ posAt ts (t + 1) x = r + 1) ∧
      (x = π ⟨r + 1, hr⟩ → posAt ts t x = r + 1 ∧ posAt ts (t + 1) x = r) ∧
      (x ≠ π ⟨r, by omega⟩ → x ≠ π ⟨r + 1, hr⟩ → posAt ts (t + 1) x = posAt ts t x) := by
  intro π r
  obtain ⟨hr, _⟩ := invSet_step_lt n ts hend hlen t ht
  refine ⟨hr, ?_, ?_, ?_⟩
  · rintro rfl
    have h1 : posAt ts t (π ⟨r, by omega⟩) = r := by simp [posAt, π]
    have h2 : posAt ts (t + 1) (π ⟨r, by omega⟩) = r + 1 := by
      simp only [posAt, list_take_succ_eq_append ts t ht, applySwaps_append, applySwaps]
      have h_eq : (π * swapAt n r) ⟨r + 1, hr⟩ = π ⟨r, by omega⟩ := by
        rw [swapAt, dite_eq_left_of_eq_true (eq_true hr)]; simp [Equiv.Perm.mul_apply]
      rw [← h_eq, Equiv.symm_apply_apply]
    exact ⟨h1, h2⟩
  · rintro rfl
    have h1 : posAt ts t (π ⟨r + 1, hr⟩) = r + 1 := by simp [posAt, π]
    have h2 : posAt ts (t + 1) (π ⟨r + 1, hr⟩) = r := by
      simp only [posAt, list_take_succ_eq_append ts t ht, applySwaps_append, applySwaps]
      have h_eq : (π * swapAt n r) ⟨r, by omega⟩ = π ⟨r + 1, hr⟩ := by
        rw [swapAt, dite_eq_left_of_eq_true (eq_true hr)]; simp [Equiv.Perm.mul_apply]
      rw [← h_eq, Equiv.symm_apply_apply]
    exact ⟨h1, h2⟩
  · intro hne1 hne2
    simp only [posAt, list_take_succ_eq_append ts t ht, applySwaps_append, applySwaps]
    have h1' : π.symm x ≠ ⟨r, by omega⟩ := fun h => hne1 (by rw [← h, Equiv.apply_symm_apply])
    have h2' : π.symm x ≠ ⟨r + 1, hr⟩ := fun h => hne2 (by rw [← h, Equiv.apply_symm_apply])
    have h_eq : (π * swapAt n r) (π.symm x) = x := by
      rw [swapAt, dite_eq_left_of_eq_true (eq_true hr)]; simp only [Equiv.Perm.mul_apply]; rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.apply_symm_apply]
    conv_lhs => rw [← h_eq, Equiv.symm_apply_apply]

lemma posAt_step_diff {n : ℕ} (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (t : ℕ) (ht : t < ts.length) (x : Fin n) :
    posAt ts (t + 1) x ≤ posAt ts t x + 1 ∧ posAt ts t x ≤ posAt ts (t + 1) x + 1 := by
  obtain ⟨hr, h1, h2, h3⟩ := posAt_step ts hend hlen t ht x
  by_cases hx1 : x = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t) ⟨ts[t], by omega⟩
  · obtain ⟨ha, hb⟩ := h1 hx1; omega
  · by_cases hx2 : x = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t) ⟨ts[t] + 1, hr⟩
    · obtain ⟨ha, hb⟩ := h2 hx2; omega
    · have := h3 hx1 hx2; omega

lemma exists_first_reach_right {n : ℕ} (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (x : Fin n) (p : ℕ) (hp0 : x.1 < p) (hpend : p ≤ n - 1 - x.1) :
    ∃ t : ℕ, ∃ ht : t < ts.length,
      posAt ts (t + 1) x = p ∧
      (∀ s ≤ t, posAt ts s x < p) ∧
      posAt ts t x = p - 1 ∧
      ts[t] = p - 1 ∧
      ∃ hr : ts[t] + 1 < n,
        x = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t) ⟨ts[t], by omega⟩ := by
  let S := Finset.univ.filter fun t : Fin (ts.length + 1) => p ≤ posAt ts t.1 x
  have hS_ne : S.Nonempty := ⟨⟨ts.length, Nat.lt_succ_self _⟩, by
    simp [S, posAt_len ts hend x, hpend]⟩
  let t0 := S.min' hS_ne
  have ht0_mem : t0 ∈ S := Finset.min'_mem S hS_ne
  have ht0_ge : p ≤ posAt ts t0.1 x := (Finset.mem_filter.mp ht0_mem).2
  have ht0_pos : 0 < t0.1 := by
    by_contra h0
    have heq : t0.1 = 0 := by omega
    rw [heq, posAt_zero] at ht0_ge
    omega
  let t := t0.1 - 1
  have ht : t < ts.length := by omega
  have hlt_all : ∀ s ≤ t, posAt ts s x < p := by
    intro s hs
    by_contra hge
    have hmem : (⟨s, by omega⟩ : Fin (ts.length + 1)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩
    have hle := Finset.min'_le S _ hmem
    change t0.1 ≤ s at hle
    omega
  have h_succ : t + 1 = t0.1 := by omega
  have ht_lt : posAt ts t x < p := hlt_all t le_rfl
  have ht1_ge : p ≤ posAt ts (t + 1) x := h_succ ▸ ht0_ge
  obtain ⟨hdiff1, _⟩ := posAt_step_diff ts hend hlen t ht x
  have h_eq : posAt ts (t + 1) x = p := by omega
  have h_prev : posAt ts t x = p - 1 := by omega
  obtain ⟨hr, h1, h2, h3⟩ := posAt_step ts hend hlen t ht x
  have hx1 : x = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t) ⟨ts[t], by omega⟩ := by
    by_contra hne1
    by_cases hx2 : x = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t) ⟨ts[t] + 1, hr⟩
    · obtain ⟨ha, hb⟩ := h2 hx2; omega
    · have := h3 hne1 hx2; omega
  have hts : ts[t] = p - 1 := by
    obtain ⟨ha, _⟩ := h1 hx1; omega
  exact ⟨t, ht, h_eq, hlt_all, h_prev, hts, hr, hx1⟩

lemma exists_first_reach_left {n : ℕ} (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (x : Fin n) (p : ℕ) (hpend : n - 1 - x.1 ≤ p) (hp0 : p < x.1) :
    ∃ t : ℕ, ∃ ht : t < ts.length,
      posAt ts (t + 1) x = p ∧
      (∀ s ≤ t, p < posAt ts s x) ∧
      posAt ts t x = p + 1 ∧
      ts[t] = p ∧
      ∃ hr : ts[t] + 1 < n,
        x = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t) ⟨ts[t] + 1, hr⟩ := by
  let S := Finset.univ.filter fun t : Fin (ts.length + 1) => posAt ts t.1 x ≤ p
  have hS_ne : S.Nonempty := ⟨⟨ts.length, Nat.lt_succ_self _⟩, by
    simp [S, posAt_len ts hend x, hpend]⟩
  let t0 := S.min' hS_ne
  have ht0_mem : t0 ∈ S := Finset.min'_mem S hS_ne
  have ht0_le : posAt ts t0.1 x ≤ p := (Finset.mem_filter.mp ht0_mem).2
  have ht0_pos : 0 < t0.1 := by
    by_contra h0
    have heq : t0.1 = 0 := by omega
    rw [heq, posAt_zero] at ht0_le
    omega
  let t := t0.1 - 1
  have ht : t < ts.length := by omega
  have hgt_all : ∀ s ≤ t, p < posAt ts s x := by
    intro s hs
    by_contra hle
    have hmem : (⟨s, by omega⟩ : Fin (ts.length + 1)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩
    have hle' := Finset.min'_le S _ hmem
    change t0.1 ≤ s at hle'
    omega
  have h_succ : t + 1 = t0.1 := by omega
  have ht_gt : p < posAt ts t x := hgt_all t le_rfl
  have ht1_le : posAt ts (t + 1) x ≤ p := h_succ ▸ ht0_le
  obtain ⟨_, hdiff2⟩ := posAt_step_diff ts hend hlen t ht x
  have h_eq : posAt ts (t + 1) x = p := by omega
  have h_prev : posAt ts t x = p + 1 := by omega
  obtain ⟨hr, h1, h2, h3⟩ := posAt_step ts hend hlen t ht x
  have hx2 : x = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t) ⟨ts[t] + 1, hr⟩ := by
    by_contra hne2
    by_cases hx1 : x = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t) ⟨ts[t], by omega⟩
    · obtain ⟨ha, hb⟩ := h1 hx1; omega
    · have := h3 hx1 hne2; omega
  have hts : ts[t] = p := by
    obtain ⟨_, hb⟩ := h2 hx2; omega
  exact ⟨t, ht, h_eq, hgt_all, h_prev, hts, hr, hx2⟩


noncomputable def libTimeA {n k : ℕ} (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (a : Fin n) (ha : a.1 < k) : ℕ :=
  (exists_first_reach_right ts hend hlen a k ha (by omega)).choose

lemma libTimeA_spec {n k : ℕ} (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (a : Fin n) (ha : a.1 < k) :
    let t := libTimeA hk ts hend hlen a ha
    ∃ ht : t < ts.length,
      posAt ts (t + 1) a = k ∧
      (∀ s ≤ t, posAt ts s a < k) ∧
      posAt ts t a = k - 1 ∧
      ts[t] = k - 1 ∧
      ∃ hr : ts[t] + 1 < n,
        a = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t) ⟨ts[t], by omega⟩ :=
  (exists_first_reach_right ts hend hlen a k ha (by omega)).choose_spec

noncomputable def libTimeC {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (c : Fin n) (hc : n - k ≤ c.1) : ℕ :=
  (exists_first_reach_left ts hend hlen c (n - k - 1) (by omega) (by omega)).choose

lemma libTimeC_spec {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (c : Fin n) (hc : n - k ≤ c.1) :
    let t := libTimeC hk0 hk ts hend hlen c hc
    ∃ ht : t < ts.length,
      posAt ts (t + 1) c = n - k - 1 ∧
      (∀ s ≤ t, n - k - 1 < posAt ts s c) ∧
      posAt ts t c = n - k ∧
      ts[t] = n - k - 1 ∧
      ∃ hr : ts[t] + 1 < n,
        c = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t) ⟨ts[t] + 1, hr⟩ := by
  rcases (exists_first_reach_left ts hend hlen c (n - k - 1) (by omega) (by omega)).choose_spec with
    ⟨ht, h1, h2, h3, h4, h5⟩
  exact ⟨ht, h1, h2, by dsimp only [libTimeC] at *; omega, h4, h5⟩

lemma isConfinedAt_of_le_libTimeA {n k : ℕ} (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (a : Fin n) (ha : a.1 < k) (t : ℕ) (ht : t ≤ libTimeA hk ts hend hlen a ha) :
    isConfinedAt n k ts t a := by
  obtain ⟨_, _, hlt, _, _, _⟩ := libTimeA_spec hk ts hend hlen a ha
  left
  refine ⟨ha, fun s hs hts hk1 => ?_⟩
  have hs_le : s ≤ libTimeA hk ts hend hlen a ha := by
    have : s < min t ts.length := hs
    omega
  have hs1_le : s + 1 ≤ libTimeA hk ts hend hlen a ha := by
    have : s < min t ts.length := hs
    omega
  have hp1 := hlt s hs_le
  have hp2 := hlt (s + 1) hs1_le
  constructor
  · intro heq
    have hst : s < ts.length := lt_of_lt_of_le hs (min_le_right _ _)
    obtain ⟨hr, h1, _, _⟩ := posAt_step ts hend hlen s hst a
    have heq' : a = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s) ⟨ts[s], by omega⟩ :=
      heq.symm.trans (congrArg _ (Fin.ext (by simp [hts])))
    have := (h1 heq').2
    omega
  · intro heq
    have hst : s < ts.length := lt_of_lt_of_le hs (min_le_right _ _)
    obtain ⟨hr, _, h2, _⟩ := posAt_step ts hend hlen s hst a
    have heq' : a = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s) ⟨ts[s] + 1, hr⟩ :=
      heq.symm.trans (congrArg _ (Fin.ext (by simp [hts])))
    have := (h2 heq').1
    omega

lemma isConfinedAt_of_le_libTimeC {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (c : Fin n) (hc : n - k ≤ c.1) (t : ℕ) (ht : t ≤ libTimeC hk0 hk ts hend hlen c hc) :
    isConfinedAt n k ts t c := by
  obtain ⟨_, _, hgt, _, _, _⟩ := libTimeC_spec hk0 hk ts hend hlen c hc
  right
  refine ⟨hc, fun s hs hts hnk => ?_⟩
  have hs_le : s ≤ libTimeC hk0 hk ts hend hlen c hc := by
    have : s < min t ts.length := hs
    omega
  have hs1_le : s + 1 ≤ libTimeC hk0 hk ts hend hlen c hc := by
    have : s < min t ts.length := hs
    omega
  have hp1 := hgt s hs_le
  have hp2 := hgt (s + 1) hs1_le
  constructor
  · intro heq
    have hst : s < ts.length := lt_of_lt_of_le hs (min_le_right _ _)
    obtain ⟨hr, h1, _, _⟩ := posAt_step ts hend hlen s hst c
    have heq' : c = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s) ⟨ts[s], by omega⟩ :=
      heq.symm.trans (congrArg _ (Fin.ext (by simp [hts])))
    have := (h1 heq').1
    omega
  · intro heq
    have hst : s < ts.length := lt_of_lt_of_le hs (min_le_right _ _)
    obtain ⟨hr, _, h2, _⟩ := posAt_step ts hend hlen s hst c
    have heq' : c = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s) ⟨ts[s] + 1, hr⟩ :=
      heq.symm.trans (congrArg _ (Fin.ext (by simp [hts])))
    have := (h2 heq').2
    omega

lemma libTimeA_lt_of_ge {n k : ℕ} (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (a : Fin n) (ha : a.1 < k) (t : ℕ) (hp : k ≤ posAt ts t a) :
    libTimeA hk ts hend hlen a ha < t := by
  obtain ⟨_, _, hlt, _, _, _⟩ := libTimeA_spec hk ts hend hlen a ha
  by_contra hle
  have := hlt t (not_lt.mp hle)
  omega

lemma libTimeC_lt_of_lt {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (c : Fin n) (hc : n - k ≤ c.1) (t : ℕ) (hp : posAt ts t c < n - k) :
    libTimeC hk0 hk ts hend hlen c hc < t := by
  obtain ⟨_, _, hgt, _, _, _⟩ := libTimeC_spec hk0 hk ts hend hlen c hc
  by_contra hle
  have := hgt t (not_lt.mp hle)
  omega

lemma libTimeA_inj {n k : ℕ} (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    {a₁ a₂ : Fin n} (ha₁ : a₁.1 < k) (ha₂ : a₂.1 < k)
    (heq : libTimeA hk ts hend hlen a₁ ha₁ = libTimeA hk ts hend hlen a₂ ha₂) :
    a₁ = a₂ := by
  obtain ⟨ht1, _, _, _, hts1, hr1, ha1_eq⟩ := libTimeA_spec hk ts hend hlen a₁ ha₁
  obtain ⟨ht2, _, _, _, hts2, hr2, ha2_eq⟩ := libTimeA_spec hk ts hend hlen a₂ ha₂
  rw [ha1_eq, ha2_eq]
  simp only [heq]

lemma libTimeC_inj {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    {c₁ c₂ : Fin n} (hc₁ : n - k ≤ c₁.1) (hc₂ : n - k ≤ c₂.1)
    (heq : libTimeC hk0 hk ts hend hlen c₁ hc₁ = libTimeC hk0 hk ts hend hlen c₂ hc₂) :
    c₁ = c₂ := by
  obtain ⟨ht1, _, _, _, hts1, hr1, hc1_eq⟩ := libTimeC_spec hk0 hk ts hend hlen c₁ hc₁
  obtain ⟨ht2, _, _, _, hts2, hr2, hc2_eq⟩ := libTimeC_spec hk0 hk ts hend hlen c₂ hc₂
  rw [hc1_eq, hc2_eq]
  simp only [heq]

lemma libTimeA_ne_libTimeC {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (a : Fin n) (ha : a.1 < k) (c : Fin n) (hc : n - k ≤ c.1) :
    libTimeA hk ts hend hlen a ha ≠ libTimeC hk0 hk ts hend hlen c hc := by
  obtain ⟨ht1, _, _, _, hts1, _⟩ := libTimeA_spec hk ts hend hlen a ha
  obtain ⟨ht2, _, _, _, hts2, _⟩ := libTimeC_spec hk0 hk ts hend hlen c hc
  intro heq
  have : ts[libTimeA hk ts hend hlen a ha] = ts[libTimeC hk0 hk ts hend hlen c hc] := by simp [heq]
  omega

lemma confinedCount_zero_iff {n k : ℕ} (ts : List ℕ) (hconf : confinedCount n k ts = 0) :
    ∀ t < ts.length, isConfinedSwap n k ts t = false := by
  intro t ht
  by_contra hne
  have htrue : isConfinedSwap n k ts t = true := by
    cases h : isConfinedSwap n k ts t <;> simp_all
  have hmem : (⟨t, ht⟩ : Fin ts.length) ∈ Finset.univ.filter fun t : Fin ts.length => isConfinedSwap n k ts t.1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩
  have hpos : 0 < confinedCount n k ts := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

lemma invSet_mem_exists_step {n : ℕ} (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    {x y : Fin n} (t : ℕ) (ht : t ≤ ts.length)
    (hinv : (x, y) ∈ invSet (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t))) :
    ∃ s < t, ∃ hs : s < ts.length, ∃ hrs : ts[s] + 1 < n,
      (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s) ⟨ts[s], by omega⟩,
       applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s) ⟨ts[s] + 1, hrs⟩) = (x, y) := by
  induction t with
  | zero => simp [applySwaps, invSet_one] at hinv
  | succ m ih =>
    have hm : m < ts.length := by omega
    obtain ⟨hr_m, _, heq_m⟩ := invSet_step_lt n ts hend hlen m hm
    rw [heq_m] at hinv
    rcases Finset.mem_insert.mp hinv with h_eq | h_old
    · exact ⟨m, Nat.lt_succ_self m, hm, hr_m, h_eq.symm⟩
    · obtain ⟨s, hs_m, hs_len, hrs, h_eq⟩ := ih (Nat.le_of_succ_le ht) h_old
      exact ⟨s, Nat.lt_succ_of_lt hs_m, hs_len, hrs, h_eq⟩

lemma libTimeA_mono {n k : ℕ} (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (hconf : confinedCount n k ts = 0)
    {a₁ a₂ : Fin n} (ha₁ : a₁.1 < k) (ha₂ : a₂.1 < k) (h12 : a₁ < a₂) :
    libTimeA hk ts hend hlen a₂ ha₂ < libTimeA hk ts hend hlen a₁ ha₁ := by
  by_contra hle
  have h1_le_2 : libTimeA hk ts hend hlen a₁ ha₁ ≤ libTimeA hk ts hend hlen a₂ ha₂ := not_lt.mp hle
  have hne : libTimeA hk ts hend hlen a₁ ha₁ ≠ libTimeA hk ts hend hlen a₂ ha₂ :=
    fun h => h12.ne (libTimeA_inj hk ts hend hlen ha₁ ha₂ h)
  have hlt : libTimeA hk ts hend hlen a₁ ha₁ < libTimeA hk ts hend hlen a₂ ha₂ :=
    lt_of_le_of_ne h1_le_2 hne
  set t₁ := libTimeA hk ts hend hlen a₁ ha₁
  obtain ⟨ht1, hp1, _, _, hts1, hr1, ha1_eq⟩ := libTimeA_spec hk ts hend hlen a₁ ha₁
  obtain ⟨_, _, hlt2, _, _, _⟩ := libTimeA_spec hk ts hend hlen a₂ ha₂
  have hp2 : posAt ts (t₁ + 1) a₂ < k := hlt2 (t₁ + 1) hlt
  have hinv : (a₁, a₂) ∈ invSet (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take (t₁ + 1))) := by
    simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨h12, ?_⟩
    rw [Fin.lt_def]
    change posAt ts (t₁ + 1) a₂ < posAt ts (t₁ + 1) a₁
    have hp1' : posAt ts (t₁ + 1) a₁ = k := hp1
    omega
  obtain ⟨s, hs_le, hs_len, hrs, h_pair⟩ := invSet_mem_exists_step ts hend hlen (t₁ + 1) ht1 hinv
  have ha_s1 : applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s) ⟨ts[s], by omega⟩ = a₁ :=
    congrArg Prod.fst h_pair
  have ha_s2 : applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s) ⟨ts[s] + 1, hrs⟩ = a₂ :=
    congrArg Prod.snd h_pair
  have hs_lt_t1 : s < t₁ := by
    by_contra hge
    have hs_eq : s = t₁ := by omega
    subst hs_eq
    have hp_a2 : posAt ts t₁ a₂ = ts[t₁] + 1 := by
      obtain ⟨_, _, h2, _⟩ := posAt_step ts hend hlen t₁ ht1 a₂
      exact (h2 ha_s2.symm).1
    have hlt_a2 := hlt2 t₁ hlt.le
    change posAt ts t₁ a₂ < k at hlt_a2
    rw [hp_a2] at hlt_a2
    have hts1' : ts[t₁] = k - 1 := hts1
    omega
  have hc1 : isConfinedAt n k ts s a₁ :=
    isConfinedAt_of_le_libTimeA hk ts hend hlen a₁ ha₁ s hs_lt_t1.le
  have hc2 : isConfinedAt n k ts s a₂ :=
    isConfinedAt_of_le_libTimeA hk ts hend hlen a₂ ha₂ s (lt_trans hs_lt_t1 hlt).le
  have hswap_t : isConfinedSwap n k ts s = true := by
    simp only [isConfinedSwap, hs_len, hrs, dite_eq_left, decide_eq_true_eq]
    rw [ha_s1, ha_s2]
    exact ⟨hc1, hc2⟩
  have hfalse := confinedCount_zero_iff ts hconf s hs_len
  simp [hswap_t] at hfalse

lemma libTimeC_mono {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (hconf : confinedCount n k ts = 0)
    {c₁ c₂ : Fin n} (hc₁ : n - k ≤ c₁.1) (hc₂ : n - k ≤ c₂.1) (h12 : c₁ < c₂) :
    libTimeC hk0 hk ts hend hlen c₁ hc₁ < libTimeC hk0 hk ts hend hlen c₂ hc₂ := by
  by_contra hle
  have h2_le_1 : libTimeC hk0 hk ts hend hlen c₂ hc₂ ≤ libTimeC hk0 hk ts hend hlen c₁ hc₁ := not_lt.mp hle
  have hne : libTimeC hk0 hk ts hend hlen c₂ hc₂ ≠ libTimeC hk0 hk ts hend hlen c₁ hc₁ :=
    fun h => h12.ne (libTimeC_inj hk0 hk ts hend hlen hc₂ hc₁ h).symm
  have hlt : libTimeC hk0 hk ts hend hlen c₂ hc₂ < libTimeC hk0 hk ts hend hlen c₁ hc₁ :=
    lt_of_le_of_ne h2_le_1 hne
  set t₂ := libTimeC hk0 hk ts hend hlen c₂ hc₂
  obtain ⟨ht2, hp2, _, _, hts2, hr2, hc2_eq⟩ := libTimeC_spec hk0 hk ts hend hlen c₂ hc₂
  obtain ⟨_, _, hgt1, _, _, _⟩ := libTimeC_spec hk0 hk ts hend hlen c₁ hc₁
  have hp1 : n - k - 1 < posAt ts (t₂ + 1) c₁ := hgt1 (t₂ + 1) hlt
  have hinv : (c₁, c₂) ∈ invSet (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take (t₂ + 1))) := by
    simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨h12, ?_⟩
    rw [Fin.lt_def]
    change posAt ts (t₂ + 1) c₂ < posAt ts (t₂ + 1) c₁
    have hp2' : posAt ts (t₂ + 1) c₂ = n - k - 1 := hp2
    omega
  obtain ⟨s, hs_le, hs_len, hrs, h_pair⟩ := invSet_mem_exists_step ts hend hlen (t₂ + 1) ht2 hinv
  have hc_s1 : applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s) ⟨ts[s], by omega⟩ = c₁ :=
    congrArg Prod.fst h_pair
  have hc_s2 : applySwaps (1 : Equiv.Perm (Fin n)) (ts.take s) ⟨ts[s] + 1, hrs⟩ = c₂ :=
    congrArg Prod.snd h_pair
  have hs_lt_t2 : s < t₂ := by
    by_contra hge
    have hs_eq : s = t₂ := by omega
    subst hs_eq
    have hp_c1 : posAt ts t₂ c₁ = ts[t₂] := by
      obtain ⟨_, h1, _, _⟩ := posAt_step ts hend hlen t₂ ht2 c₁
      exact (h1 hc_s1.symm).1
    have hgt_c1 := hgt1 t₂ hlt.le
    change n - k - 1 < posAt ts t₂ c₁ at hgt_c1
    rw [hp_c1] at hgt_c1
    have hts2' : ts[t₂] = n - k - 1 := hts2
    omega
  have hc1' : isConfinedAt n k ts s c₁ :=
    isConfinedAt_of_le_libTimeC hk0 hk ts hend hlen c₁ hc₁ s (lt_trans hs_lt_t2 hlt).le
  have hc2' : isConfinedAt n k ts s c₂ :=
    isConfinedAt_of_le_libTimeC hk0 hk ts hend hlen c₂ hc₂ s hs_lt_t2.le
  have hswap_t : isConfinedSwap n k ts s = true := by
    simp only [isConfinedSwap, hs_len, hrs, dite_eq_left, decide_eq_true_eq]
    rw [hc_s1, hc_s2]
    exact ⟨hc1', hc2'⟩
  have hfalse := confinedCount_zero_iff ts hconf s hs_len
  simp [hswap_t] at hfalse


lemma list_count_take_eq_card (l : List Bool) (idx : ℕ) (b : Bool) :
    (Finset.univ.filter fun j : Fin l.length => j.1 < idx ∧ l[j.1] = b).card = (l.take idx).count b := by
  rw [Finset.card_filter]
  induction l generalizing idx with
  | nil => simp
  | cons x xs ih =>
    cases idx with
    | zero => simp
    | succ m =>
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ, List.take_succ_cons, List.count_cons, ← ih m]
      simp only [Fin.val_zero, Nat.zero_lt_succ, true_and, List.getElem_cons_zero,
        Fin.val_succ, Nat.add_lt_add_iff_right, List.getElem_cons_succ, Bool.beq_eq_decide_eq]
      rw [add_comm]
      congr 1
      by_cases hxb : x = b <;> simp [hxb]

lemma list_count_drop_eq_card (l : List Bool) (idx : ℕ) (b : Bool) :
    (Finset.univ.filter fun j : Fin l.length => idx ≤ j.1 ∧ l[j.1] = b).card = (l.drop idx).count b := by
  rw [Finset.card_filter]
  induction l generalizing idx with
  | nil => simp
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ, List.drop_zero, List.count_cons]
      have h0 := ih 0
      simp only [List.drop_zero, Nat.zero_le, true_and] at h0
      simp only [Fin.val_zero, Nat.zero_le, true_and, List.getElem_cons_zero,
        Fin.val_succ, List.getElem_cons_succ, Bool.beq_eq_decide_eq]
      rw [h0, add_comm]
      congr 1
      by_cases hxb : x = b <;> simp [hxb]
    | succ m =>
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ, List.drop_succ_cons, ← ih m]
      simp only [Fin.val_zero, Nat.not_add_one_le_zero, false_and, ↓reduceIte, zero_add,
        Fin.val_succ, List.getElem_cons_succ]
      exact Finset.sum_congr rfl fun j _ => by simp only [Nat.add_le_add_iff_right]

lemma sum_sub_range (k : ℕ) : ∑ j ∈ Finset.range k, (k - j) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [ih, ← Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    congr 1; ring

noncomputable def reachR {n : ℕ} (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2) (hn : 2 ≤ n)
    (a : Fin n) (p : ℕ) : Fin ts.length :=
  if h : a.1 < p ∧ p ≤ n - 1 - a.1 then
    ⟨(exists_first_reach_right ts hend hlen a p h.1 h.2).choose,
     (exists_first_reach_right ts hend hlen a p h.1 h.2).choose_spec.1⟩
  else ⟨0, by rw [hlen]; exact Nat.div_pos (Nat.mul_le_mul hn (Nat.sub_pos_of_lt (by omega))) (by decide)⟩

lemma reachR_spec {n : ℕ} (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2) (hn : 2 ≤ n)
    (a : Fin n) (p : ℕ) (h : a.1 < p ∧ p ≤ n - 1 - a.1) :
    let t := (reachR ts hend hlen hn a p).1
    posAt ts (t + 1) a = p ∧
    (∀ s ≤ t, posAt ts s a < p) ∧
    ts[t] = p - 1 ∧
    ∃ hr : ts[t] + 1 < n, a = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t) ⟨ts[t], by omega⟩ := by
  simp only [reachR, dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨_, h1, h2, _, h4, h5⟩ := (exists_first_reach_right ts hend hlen a p h.1 h.2).choose_spec
  exact ⟨h1, h2, h4, h5⟩

noncomputable def reachL {n : ℕ} (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2) (hn : 2 ≤ n)
    (c : Fin n) (p : ℕ) : Fin ts.length :=
  if h : n - 1 - c.1 ≤ p ∧ p < c.1 then
    ⟨(exists_first_reach_left ts hend hlen c p h.1 h.2).choose,
     (exists_first_reach_left ts hend hlen c p h.1 h.2).choose_spec.1⟩
  else ⟨0, by rw [hlen]; exact Nat.div_pos (Nat.mul_le_mul hn (Nat.sub_pos_of_lt (by omega))) (by decide)⟩

lemma reachL_spec {n : ℕ} (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2) (hn : 2 ≤ n)
    (c : Fin n) (p : ℕ) (h : n - 1 - c.1 ≤ p ∧ p < c.1) :
    let t := (reachL ts hend hlen hn c p).1
    posAt ts (t + 1) c = p ∧
    (∀ s ≤ t, p < posAt ts s c) ∧
    ts[t] = p ∧
    ∃ hr : ts[t] + 1 < n, c = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t) ⟨ts[t] + 1, hr⟩ := by
  simp only [reachL, dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨_, h1, h2, _, h4, h5⟩ := (exists_first_reach_left ts hend hlen c p h.1 h.2).choose_spec
  exact ⟨h1, h2, h4, h5⟩


lemma list_count_map_eq_filter {α : Type*} (f : α → Bool) (xs : List α) (b : Bool) :
    (xs.map f).count b = (xs.filter fun x => decide (f x = b)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, List.filter_cons, ih]
    by_cases h : f x = b <;> simp [h]

noncomputable def libA_fin {n k : ℕ} (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (a : Fin n) (ha : a.1 < k) : Fin ts.length :=
  ⟨libTimeA hk ts hend hlen a ha, (libTimeA_spec hk ts hend hlen a ha).1⟩

noncomputable def libC_fin {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (c : Fin n) (hc : n - k ≤ c.1) : Fin ts.length :=
  ⟨libTimeC hk0 hk ts hend hlen c hc, (libTimeC_spec hk0 hk ts hend hlen c hc).1⟩

noncomputable def SA_set {n k : ℕ} (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2) (hn : 2 ≤ n) : Finset (Fin ts.length) :=
  ((Finset.univ.filter fun a : Fin n => a.1 < k).sigma fun a =>
    Finset.Icc (a.1 + 1) k ∪ Finset.Icc (n - k) (n - 1 - a.1)).image
    fun ap => reachR ts hend hlen hn ap.1 ap.2

noncomputable def SC_set {n k : ℕ} (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2) (hn : 2 ≤ n) : Finset (Fin ts.length) :=
  ((Finset.univ.filter fun c : Fin n => n - k ≤ c.1).sigma fun c =>
    Finset.Icc (n - 1 - c.1) (k - 1) ∪ Finset.Icc (n - 1 - k) (c.1 - 1)).image
    fun cp => reachL ts hend hlen hn cp.1 cp.2

lemma SA_set_card {n k : ℕ} (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2) (hn : 2 ≤ n) :
    (SA_set (k := k) ts hend hlen hn).card = k * (k + 1) := by
  classical
  let A_dom : Finset (Σ _ : Fin n, ℕ) :=
    (Finset.univ.filter fun a : Fin n => a.1 < k).sigma fun a =>
      Finset.Icc (a.1 + 1) k ∪ Finset.Icc (n - k) (n - 1 - a.1)
  have hA_dom_valid : ∀ ap ∈ A_dom, ap.1.1 < ap.2 ∧ ap.2 ≤ n - 1 - ap.1.1 := by
    rintro ⟨a, p⟩ hap
    simp only [A_dom, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_Icc] at hap
    rcases hap.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only <;> omega
  have hA_inj : Set.InjOn (fun ap : Σ _ : Fin n, ℕ => reachR ts hend hlen hn ap.1 ap.2) A_dom := by
    rintro ⟨a₁, p₁⟩ h1 ⟨a₂, p₂⟩ h2 heq
    have hv1 := hA_dom_valid _ h1
    have hv2 := hA_dom_valid _ h2
    dsimp only at hv1 hv2
    obtain ⟨_, _, hts1, hr1, ha1⟩ := reachR_spec ts hend hlen hn a₁ p₁ hv1
    obtain ⟨_, _, hts2, hr2, ha2⟩ := reachR_spec ts hend hlen hn a₂ p₂ hv2
    have hval : (reachR ts hend hlen hn a₁ p₁).1 = (reachR ts hend hlen hn a₂ p₂).1 := congrArg Fin.val heq
    have hp : p₁ = p₂ := by
      have : ts[(reachR ts hend hlen hn a₁ p₁).1] = ts[(reachR ts hend hlen hn a₂ p₂).1] := by simp [hval]
      omega
    have ha : a₁ = a₂ := by
      rw [ha1, ha2]; simp only [hval]
    subst ha hp; rfl
  change (A_dom.image fun ap => reachR ts hend hlen hn ap.1 ap.2).card = k * (k + 1)
  rw [Finset.card_image_of_injOn hA_inj]
  simp only [A_dom, Finset.card_sigma]
  have h1 : ∀ a ∈ Finset.univ.filter (fun a : Fin n => a.1 < k),
      (Finset.Icc (a.1 + 1) k ∪ Finset.Icc (n - k) (n - 1 - a.1)).card = 2 * (k - a.1) := by
    intro a ha
    have ha_k : a.1 < k := (Finset.mem_filter.mp ha).2
    rw [Finset.card_union_of_disjoint]
    · simp only [Nat.card_Icc]; omega
    · rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have hbij : ∑ a ∈ Finset.univ.filter (fun a : Fin n => a.1 < k), (k - a.1) =
      ∑ j ∈ Finset.range k, (k - j) := by
    refine Finset.sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
    · intro a ha; exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
    · intro a₁ _ a₂ _ h; exact Fin.ext h
    · intro j hj; have hj' := Finset.mem_range.mp hj
      exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
    · intro a _; rfl
  rw [hbij, sum_sub_range]
  have h2 : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
  omega

lemma SC_set_card {n k : ℕ} (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2) (hn : 2 ≤ n) :
    (SC_set (k := k) ts hend hlen hn).card = k * (k + 1) := by
  classical
  let C_dom : Finset (Σ _ : Fin n, ℕ) :=
    (Finset.univ.filter fun c : Fin n => n - k ≤ c.1).sigma fun c =>
      Finset.Icc (n - 1 - c.1) (k - 1) ∪ Finset.Icc (n - 1 - k) (c.1 - 1)
  have hC_dom_valid : ∀ cp ∈ C_dom, n - 1 - cp.1.1 ≤ cp.2 ∧ cp.2 < cp.1.1 := by
    rintro ⟨c, p⟩ hcp
    simp only [C_dom, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_Icc] at hcp
    rcases hcp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only <;> omega
  have hC_inj : Set.InjOn (fun cp : Σ _ : Fin n, ℕ => reachL ts hend hlen hn cp.1 cp.2) C_dom := by
    rintro ⟨c₁, p₁⟩ h1 ⟨c₂, p₂⟩ h2 heq
    have hv1 := hC_dom_valid _ h1
    have hv2 := hC_dom_valid _ h2
    dsimp only at hv1 hv2
    obtain ⟨_, _, hts1, hr1, hc1⟩ := reachL_spec ts hend hlen hn c₁ p₁ hv1
    obtain ⟨_, _, hts2, hr2, hc2⟩ := reachL_spec ts hend hlen hn c₂ p₂ hv2
    have hval : (reachL ts hend hlen hn c₁ p₁).1 = (reachL ts hend hlen hn c₂ p₂).1 := congrArg Fin.val heq
    have hp : p₁ = p₂ := by
      have : ts[(reachL ts hend hlen hn c₁ p₁).1] = ts[(reachL ts hend hlen hn c₂ p₂).1] := by simp [hval]
      omega
    have hc : c₁ = c₂ := by
      rw [hc1, hc2]; simp only [hval]
    subst hc hp; rfl
  change (C_dom.image fun cp => reachL ts hend hlen hn cp.1 cp.2).card = k * (k + 1)
  rw [Finset.card_image_of_injOn hC_inj]
  simp only [C_dom, Finset.card_sigma]
  have h1 : ∀ c ∈ Finset.univ.filter (fun c : Fin n => n - k ≤ c.1),
      (Finset.Icc (n - 1 - c.1) (k - 1) ∪ Finset.Icc (n - 1 - k) (c.1 - 1)).card =
        2 * (c.1 - (n - k) + 1) := by
    intro c hc
    have hc_nk : n - k ≤ c.1 := (Finset.mem_filter.mp hc).2
    rw [Finset.card_union_of_disjoint]
    · simp only [Nat.card_Icc]; omega
    · rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have hbij : ∑ c ∈ Finset.univ.filter (fun c : Fin n => n - k ≤ c.1), (c.1 - (n - k) + 1) =
      ∑ j ∈ Finset.range k, (k - j) := by
    refine Finset.sum_bij (fun c _ => n - 1 - c.1) ?_ ?_ ?_ ?_
    · intro c hc; have hc' := (Finset.mem_filter.mp hc).2; exact Finset.mem_range.mpr (by omega)
    · intro c₁ hc₁ c₂ hc₂ h
      have h1' := (Finset.mem_filter.mp hc₁).2
      have h2' := (Finset.mem_filter.mp hc₂).2
      exact Fin.ext (by omega)
    · intro j hj; have hj' := Finset.mem_range.mp hj
      exact ⟨⟨n - 1 - j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
    · intro c hc; have hc' := (Finset.mem_filter.mp hc).2; omega
  rw [hbij, sum_sub_range]
  have h2 : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
  omega

lemma SA_set_crit {n k : ℕ} (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2) (hn : 2 ≤ n) :
    ∀ t ∈ SA_set (k := k) ts hend hlen hn, isCritical n k ts[t.1] = true := by
  intro t ht
  obtain ⟨⟨a, p⟩, hap, rfl⟩ := Finset.mem_image.mp ht
  simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_Icc] at hap
  have hv : a.1 < p ∧ p ≤ n - 1 - a.1 := by
    rcases hap.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  obtain ⟨_, _, hts, _⟩ := reachR_spec ts hend hlen hn a p hv
  simp only [isCritical, decide_eq_true_eq]
  rcases hap.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

lemma SC_set_crit {n k : ℕ} (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2) (hn : 2 ≤ n) :
    ∀ t ∈ SC_set (k := k) ts hend hlen hn, isCritical n k ts[t.1] = true := by
  intro t ht
  obtain ⟨⟨c, p⟩, hcp, rfl⟩ := Finset.mem_image.mp ht
  simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_Icc] at hcp
  have hv : n - 1 - c.1 ≤ p ∧ p < c.1 := by
    rcases hcp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  obtain ⟨_, _, hts, _⟩ := reachL_spec ts hend hlen hn c p hv
  simp only [isCritical, decide_eq_true_eq]
  rcases hcp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

lemma sort_lt_of_nodup {α : Type*} [LinearOrder α] (l : List α)
    (hnd : l.Nodup) (hs : l.Pairwise (· ≤ ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    l[i] < l[j] := by
  have hle : l[i] ≤ l[j] := (List.pairwise_iff_getElem.mp hs) i j hi hj hij
  have hne : l[i] ≠ l[j] := fun h =>
    hij.ne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h))
  exact lt_of_le_of_ne hle hne

private lemma applySwaps_take_succ_congr {n : ℕ} (ts : List ℕ) {t₁ t₂ : Fin ts.length}
    (ht : t₁ = t₂) (h1 : ts[t₁.1] + 1 < n) (h2 : ts[t₂.1] + 1 < n) :
    applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t₁.1) ⟨ts[t₁.1] + 1, h1⟩ =
    applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t₂.1) ⟨ts[t₂.1] + 1, h2⟩ := by
  subst ht; rfl

private lemma applySwaps_take_congr {n : ℕ} (ts : List ℕ) {t₁ t₂ : Fin ts.length}
    (ht : t₁ = t₂) (h1 : ts[t₁.1] < n) (h2 : ts[t₂.1] < n) :
    applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t₁.1) ⟨ts[t₁.1], h1⟩ =
    applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t₂.1) ⟨ts[t₂.1], h2⟩ := by
  subst ht; rfl

private lemma getElem_fin_congr {α : Type*} {l : List α} {m : ℕ} (hm : m = l.length)
    {a b : Fin m} (h : a = b) :
    l[a.1]'(hm ▸ a.2) = l[b.1]'(hm ▸ b.2) := by
  subst h; rfl

private lemma criticalCount_eq_card (n k : ℕ) (ts : List ℕ) :
    criticalCount n k ts =
      (Finset.univ.filter fun t : Fin ts.length => isCritical n k ts[t.1] = true).card := by
  simp only [criticalCount]
  induction ts with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    rw [Finset.card_filter] at ih ⊢
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ← ih]
    by_cases hc : isCritical n k x = true <;> simp [hc, Nat.add_comm]

private lemma map_lt_aux {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2) (hn2 : 2 ≤ n)
    (sortedTimes : List (Fin ts.length))
    (hlibC_mem : ∀ c (hc : n - k ≤ c.1), libC_fin hk0 hk ts hend hlen c hc ∈ sortedTimes)
    (l : List Bool) (hl_len : l.length = sortedTimes.length)
    (hl_def : l = sortedTimes.map fun t => decide (ts[t.1] = k - 1)) :
    ∀ t ∈ (SA_set (k := k) ts hend hlen hn2 ∩ SC_set (k := k) ts hend hlen hn2).filter (fun t => ts[t.1] < k),
      ∃ idx : Fin l.length, l[idx.1] = false ∧
        ∃ (a : Fin n) (ha : a.1 < k) (c : Fin n) (hc : n - k ≤ c.1) (hr : ts[t.1] + 1 < n),
          a = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t.1) ⟨ts[t.1], by omega⟩ ∧
          c = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t.1) ⟨ts[t.1] + 1, hr⟩ ∧
          sortedTimes[idx.1]'(hl_len ▸ idx.2) = libC_fin hk0 hk ts hend hlen c hc ∧
          libTimeC hk0 hk ts hend hlen c hc < t.1 ∧
          t.1 ≤ libTimeA hk ts hend hlen a ha ∧
          n - 1 - c.1 ≤ ts[t.1] := by
  intro t ht
  obtain ⟨ht_inter, hts_lt⟩ := Finset.mem_filter.mp ht
  obtain ⟨htA, htC⟩ := Finset.mem_inter.mp ht_inter
  obtain ⟨⟨a, pa⟩, hap, hta⟩ := Finset.mem_image.mp htA
  obtain ⟨⟨c, pc⟩, hcp, htc⟩ := Finset.mem_image.mp htC
  have ha_k : a.1 < k := (Finset.mem_filter.mp (Finset.mem_sigma.mp hap).1).2
  have hc_nk : n - k ≤ c.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hcp).1).2
  have hva : a.1 < pa ∧ pa ≤ n - 1 - a.1 := by
    simp only [Finset.mem_sigma, Finset.mem_union, Finset.mem_Icc] at hap
    rcases hap.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hvc : n - 1 - c.1 ≤ pc ∧ pc < c.1 := by
    simp only [Finset.mem_sigma, Finset.mem_union, Finset.mem_Icc] at hcp
    rcases hcp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  obtain ⟨hpa1, hpa2, htsa, hra, ha_eq⟩ := reachR_spec ts hend hlen hn2 a pa hva
  obtain ⟨hpc1, hpc2, htsc, hrc, hc_eq⟩ := reachL_spec ts hend hlen hn2 c pc hvc
  dsimp only at hta htc
  subst hta
  have htc_val : (reachL ts hend hlen hn2 c pc).1 = (reachR ts hend hlen hn2 a pa).1 :=
    congrArg Fin.val htc
  have hc_eq' : c = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take (reachR ts hend hlen hn2 a pa).1)
      ⟨ts[(reachR ts hend hlen hn2 a pa).1] + 1, hra⟩ :=
    hc_eq.trans (applySwaps_take_succ_congr ts htc hrc hra)
  have hpos_c : posAt ts (reachR ts hend hlen hn2 a pa).1 c = ts[(reachR ts hend hlen hn2 a pa).1] + 1 := by
    obtain ⟨_, _, h2, _⟩ := posAt_step ts hend hlen (reachR ts hend hlen hn2 a pa).1 (reachR ts hend hlen hn2 a pa).2 c
    exact (h2 hc_eq').1
  have hlibC_lt : libTimeC hk0 hk ts hend hlen c hc_nk < (reachR ts hend hlen hn2 a pa).1 :=
    libTimeC_lt_of_lt hk0 hk ts hend hlen c hc_nk _ (by omega)
  have hpa_le_k : pa ≤ k := by omega
  have ht_le_libA : (reachR ts hend hlen hn2 a pa).1 ≤ libTimeA hk ts hend hlen a ha_k := by
    by_contra hlt_lib
    have hlib_lt : libTimeA hk ts hend hlen a ha_k < (reachR ts hend hlen hn2 a pa).1 := not_le.mp hlt_lib
    have hpos_a_at_lib := (libTimeA_spec hk ts hend hlen a ha_k).2.1
    have hpos_a_lt := hpa2 (libTimeA hk ts hend hlen a ha_k + 1) hlib_lt
    omega
  obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp (hlibC_mem c hc_nk)
  let idx : Fin l.length := ⟨i, hl_len ▸ hi_len⟩
  have hl_idx : l[idx.1] = false := by
    have h1 : ∀ (l' : List Bool) (h : l = l') (hi1 : i < l.length) (hi2 : i < l'.length),
        l[i]'hi1 = l'[i]'hi2 := by intro l' h _ _; subst h; rfl
    rw [h1 _ hl_def idx.2 (by rw [List.length_map, ← hl_len]; exact idx.2), List.getElem_map]
    have hts_c : ts[(libC_fin hk0 hk ts hend hlen c hc_nk).1] = n - k - 1 :=
      (libTimeC_spec hk0 hk ts hend hlen c hc_nk).2.2.2.2.1
    have h_ts_i : ts[(sortedTimes[i]'hi_len).1] = ts[(libC_fin hk0 hk ts hend hlen c hc_nk).1] :=
      congrArg (fun t : Fin ts.length => ts[t.1]) hi_eq
    change decide (ts[(sortedTimes[i]'hi_len).1] = k - 1) = false
    rw [h_ts_i, hts_c, decide_eq_false_iff_not]
    omega
  have hpc_ge : n - 1 - c.1 ≤ ts[(reachR ts hend hlen hn2 a pa).1] := by
    have hts_eq : ts[(reachR ts hend hlen hn2 a pa).1] = ts[(reachL ts hend hlen hn2 c pc).1] := by
      simp [htc_val]
    omega
  exact ⟨idx, hl_idx, a, ha_k, c, hc_nk, hra, ha_eq, hc_eq', hi_eq, hlibC_lt, ht_le_libA, hpc_ge⟩

private lemma map_ge_aux {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2) (hn2 : 2 ≤ n)
    (sortedTimes : List (Fin ts.length))
    (hlibA_mem : ∀ a (ha : a.1 < k), libA_fin hk ts hend hlen a ha ∈ sortedTimes)
    (l : List Bool) (hl_len : l.length = sortedTimes.length)
    (hl_def : l = sortedTimes.map fun t => decide (ts[t.1] = k - 1)) :
    ∀ t ∈ (SA_set (k := k) ts hend hlen hn2 ∩ SC_set (k := k) ts hend hlen hn2).filter (fun t => n - 1 - k ≤ ts[t.1]),
      ∃ idx : Fin l.length, l[idx.1] = true ∧
        ∃ (a : Fin n) (ha : a.1 < k) (c : Fin n) (hc : n - k ≤ c.1) (hr : ts[t.1] + 1 < n),
          a = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t.1) ⟨ts[t.1], by omega⟩ ∧
          c = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t.1) ⟨ts[t.1] + 1, hr⟩ ∧
          sortedTimes[idx.1]'(hl_len ▸ idx.2) = libA_fin hk ts hend hlen a ha ∧
          libTimeA hk ts hend hlen a ha < t.1 ∧
          t.1 ≤ libTimeC hk0 hk ts hend hlen c hc ∧
          ts[t.1] ≤ n - 2 - a.1 := by
  intro t ht
  obtain ⟨ht_inter, hts_ge⟩ := Finset.mem_filter.mp ht
  obtain ⟨htA, htC⟩ := Finset.mem_inter.mp ht_inter
  obtain ⟨⟨a, pa⟩, hap, hta⟩ := Finset.mem_image.mp htA
  obtain ⟨⟨c, pc⟩, hcp, htc⟩ := Finset.mem_image.mp htC
  have ha_k : a.1 < k := (Finset.mem_filter.mp (Finset.mem_sigma.mp hap).1).2
  have hc_nk : n - k ≤ c.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hcp).1).2
  have hva : a.1 < pa ∧ pa ≤ n - 1 - a.1 := by
    simp only [Finset.mem_sigma, Finset.mem_union, Finset.mem_Icc] at hap
    rcases hap.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hvc : n - 1 - c.1 ≤ pc ∧ pc < c.1 := by
    simp only [Finset.mem_sigma, Finset.mem_union, Finset.mem_Icc] at hcp
    rcases hcp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  obtain ⟨hpa1, hpa2, htsa, hra, ha_eq⟩ := reachR_spec ts hend hlen hn2 a pa hva
  obtain ⟨hpc1, hpc2, htsc, hrc, hc_eq⟩ := reachL_spec ts hend hlen hn2 c pc hvc
  dsimp only at hta htc
  subst htc
  have hta_val : (reachR ts hend hlen hn2 a pa).1 = (reachL ts hend hlen hn2 c pc).1 :=
    congrArg Fin.val hta
  have ha_eq' : a = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take (reachL ts hend hlen hn2 c pc).1)
      ⟨ts[(reachL ts hend hlen hn2 c pc).1], by omega⟩ :=
    ha_eq.trans (applySwaps_take_congr ts hta (by omega) (by omega))
  have hpos_a : posAt ts (reachL ts hend hlen hn2 c pc).1 a = ts[(reachL ts hend hlen hn2 c pc).1] := by
    obtain ⟨_, h1, _, _⟩ := posAt_step ts hend hlen (reachL ts hend hlen hn2 c pc).1 (reachL ts hend hlen hn2 c pc).2 a
    exact (h1 ha_eq').1
  have hlibA_lt : libTimeA hk ts hend hlen a ha_k < (reachL ts hend hlen hn2 c pc).1 :=
    libTimeA_lt_of_ge hk ts hend hlen a ha_k _ (by omega)
  have hpc_ge : n - 1 - k ≤ pc := by omega
  have ht_le_libC : (reachL ts hend hlen hn2 c pc).1 ≤ libTimeC hk0 hk ts hend hlen c hc_nk := by
    by_contra hlt_lib
    have hlib_lt : libTimeC hk0 hk ts hend hlen c hc_nk < (reachL ts hend hlen hn2 c pc).1 := not_le.mp hlt_lib
    have hpos_c_at_lib := (libTimeC_spec hk0 hk ts hend hlen c hc_nk).2.1
    have hpos_c_gt := hpc2 (libTimeC hk0 hk ts hend hlen c hc_nk + 1) hlib_lt
    omega
  obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp (hlibA_mem a ha_k)
  let idx : Fin l.length := ⟨i, hl_len ▸ hi_len⟩
  have hl_idx : l[idx.1] = true := by
    have h1 : ∀ (l' : List Bool) (h : l = l') (hi1 : i < l.length) (hi2 : i < l'.length),
        l[i]'hi1 = l'[i]'hi2 := by intro l' h _ _; subst h; rfl
    rw [h1 _ hl_def idx.2 (by rw [List.length_map, ← hl_len]; exact idx.2), List.getElem_map]
    simp only [hi_eq, decide_eq_true_eq]
    exact (libTimeA_spec hk ts hend hlen a ha_k).2.2.2.2.1
  have hpa_le : ts[(reachL ts hend hlen hn2 c pc).1] ≤ n - 2 - a.1 := by
    have hts_eq : ts[(reachL ts hend hlen hn2 c pc).1] = ts[(reachR ts hend hlen hn2 a pa).1] := by
      simp [hta_val]
    omega
  exact ⟨idx, hl_idx, a, ha_k, c, hc_nk, hrc, ha_eq', hc_eq, hi_eq, hlibA_lt, ht_le_libC, hpa_le⟩


private lemma fiber_lt_aux {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2) (hn2 : 2 ≤ n)
    (hconf0 : confinedCount n k ts = 0)
    (sortedTimes : List (Fin ts.length))
    (hsort_lt : ∀ i j (hi : i < sortedTimes.length) (hj : j < sortedTimes.length),
      i < j → sortedTimes[i] < sortedTimes[j])
    (hlibA_mem : ∀ a (ha : a.1 < k), libA_fin hk ts hend hlen a ha ∈ sortedTimes)
    (hlibC_mem : ∀ c (hc : n - k ≤ c.1), libC_fin hk0 hk ts hend hlen c hc ∈ sortedTimes)
    (h_in_libTimes : ∀ t ∈ sortedTimes,
      (∃ (a : Fin n) (ha : a.1 < k), t = libA_fin hk ts hend hlen a ha) ∨
      (∃ (c : Fin n) (hc : n - k ≤ c.1), t = libC_fin hk0 hk ts hend hlen c hc))
    (l : List Bool) (hl_len : l.length = sortedTimes.length)
    (hl_def : l = sortedTimes.map fun t => decide (ts[t.1] = k - 1))
    (idx : Fin l.length) (hl_f : l[idx.1] = false) :
    ((SA_set (k := k) ts hend hlen hn2 ∩ SC_set (k := k) ts hend hlen hn2).filter fun t => ts[t.1] < k ∧
      ∃ (c : Fin n) (hc : n - k ≤ c.1), sortedTimes[idx.1]'(hl_len ▸ idx.2) = libC_fin hk0 hk ts hend hlen c hc ∧
        ∃ hr : ts[t.1] + 1 < n, c = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t.1) ⟨ts[t.1] + 1, hr⟩).card
    ≤ libTerm l idx.1 := by
  classical
  have h_map_lt := map_lt_aux hk0 hk ts hend hlen hn2 sortedTimes hlibC_mem l hl_len hl_def
  simp only [libTerm, idx.2, dite_eq_left, hl_f, Bool.not_false, le_min_iff]
  have hmem_lib : sortedTimes[idx.1]'(hl_len ▸ idx.2) ∈ sortedTimes := List.getElem_mem _
  have hc_ex : ∃ (c : Fin n) (hc : n - k ≤ c.1), sortedTimes[idx.1]'(hl_len ▸ idx.2) = libC_fin hk0 hk ts hend hlen c hc := by
    rcases h_in_libTimes _ hmem_lib with ⟨a, ha, heq⟩ | ⟨c, hc, heq⟩
    · exfalso
      have h_get : l[idx.1] = decide (ts[(sortedTimes[idx.1]'(hl_len ▸ idx.2)).1] = k - 1) := by
        have h1 : ∀ (l' : List Bool) (h : l = l') (hi1 : idx.1 < l.length) (hi2 : idx.1 < l'.length),
            l[idx.1]'hi1 = l'[idx.1]'hi2 := by intro l' h _ _; subst h; rfl
        rw [h1 _ hl_def idx.2 (by rw [List.length_map, ← hl_len]; exact idx.2), List.getElem_map]
      have h_eq' : decide (ts[(sortedTimes[idx.1]'(hl_len ▸ idx.2)).1] = k - 1) =
          decide (ts[(libA_fin hk ts hend hlen a ha).1] = k - 1) :=
        congrArg (fun t : Fin ts.length => decide (ts[t.1] = k - 1)) heq
      have hta : ts[(libA_fin hk ts hend hlen a ha).1] = k - 1 :=
        (libTimeA_spec hk ts hend hlen a ha).2.2.2.2.1
      have h_bad : (false : Bool) = true := hl_f.symm.trans (h_get.trans (h_eq'.trans (by simp [hta]))); cases h_bad
    · exact ⟨c, hc, heq⟩
  obtain ⟨c, hc_nk, hidx_c⟩ := hc_ex
  set F := (SA_set (k := k) ts hend hlen hn2 ∩ SC_set (k := k) ts hend hlen hn2).filter fun t => ts[t.1] < k ∧
    ∃ (c' : Fin n) (hc' : n - k ≤ c'.1), sortedTimes[idx.1]'(hl_len ▸ idx.2) = libC_fin hk0 hk ts hend hlen c' hc' ∧
      ∃ hr : ts[t.1] + 1 < n, c' = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t.1) ⟨ts[t.1] + 1, hr⟩
  have hF_prop : ∀ t ∈ F, t ∈ (SA_set (k := k) ts hend hlen hn2 ∩ SC_set (k := k) ts hend hlen hn2).filter (fun t => ts[t.1] < k) ∧
      ∃ (a : Fin n) (ha : a.1 < k) (hr : ts[t.1] + 1 < n),
        a = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t.1) ⟨ts[t.1], by omega⟩ ∧
        c = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t.1) ⟨ts[t.1] + 1, hr⟩ ∧
        libTimeC hk0 hk ts hend hlen c hc_nk < t.1 ∧
        t.1 ≤ libTimeA hk ts hend hlen a ha ∧
        n - 1 - c.1 ≤ ts[t.1] := by
    intro t ht
    obtain ⟨ht_inter, hts_lt, c', hc', hidx_c', hr', hc'_eq⟩ := Finset.mem_filter.mp ht
    have hc_eq' : c = c' := libTimeC_inj hk0 hk ts hend hlen hc_nk hc'
      (congrArg Fin.val (hidx_c.symm.trans hidx_c'))
    subst hc_eq'
    obtain ⟨_, _, a, ha_k, c'', _, _, ha_eq'', hc''_eq, _, hlibC_lt, ht_le_libA, hpc_ge⟩ :=
      h_map_lt t (Finset.mem_filter.mpr ⟨ht_inter, hts_lt⟩)
    have hc_eq'' : c = c'' := by rw [hc'_eq, hc''_eq]
    subst hc_eq''
    exact ⟨Finset.mem_filter.mpr ⟨ht_inter, hts_lt⟩, a, ha_k, hr', ha_eq'', hc'_eq, hlibC_lt, ht_le_libA, hpc_ge⟩
  constructor
  · have hF_le : F.card ≤ c.1 - (n - k) + 1 := by
      have hinj : Set.InjOn (fun t : Fin ts.length => ts[t.1]) F := by
        intro t₁ ht₁ t₂ ht₂ heq
        obtain ⟨ht1_f, _, _, hr₁, _, hc1, _, _, _⟩ := hF_prop t₁ ht₁
        obtain ⟨ht2_f, _, _, hr₂, _, hc2, _, _, _⟩ := hF_prop t₂ ht₂
        have ht1_C := (Finset.mem_inter.mp (Finset.mem_filter.mp ht1_f).1).2
        have ht2_C := (Finset.mem_inter.mp (Finset.mem_filter.mp ht2_f).1).2
        obtain ⟨⟨c₁, p₁⟩, hcp₁, htc₁⟩ := Finset.mem_image.mp ht1_C
        obtain ⟨⟨c₂, p₂⟩, hcp₂, htc₂⟩ := Finset.mem_image.mp ht2_C
        have hvc₁ : n - 1 - c₁.1 ≤ p₁ ∧ p₁ < c₁.1 := by
          simp only [Finset.mem_sigma, Finset.mem_union, Finset.mem_Icc] at hcp₁
          rcases hcp₁.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        have hvc₂ : n - 1 - c₂.1 ≤ p₂ ∧ p₂ < c₂.1 := by
          simp only [Finset.mem_sigma, Finset.mem_union, Finset.mem_Icc] at hcp₂
          rcases hcp₂.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        obtain ⟨_, _, hts₁, hrc₁, hc₁_eq⟩ := reachL_spec ts hend hlen hn2 c₁ p₁ hvc₁
        obtain ⟨_, _, hts₂, hrc₂, hc₂_eq⟩ := reachL_spec ts hend hlen hn2 c₂ p₂ hvc₂
        dsimp only at htc₁ htc₂
        have hc1' : c₁ = c := hc₁_eq.trans ((applySwaps_take_succ_congr ts htc₁ hrc₁ hr₁).trans hc1.symm)
        have hc2' : c₂ = c := hc₂_eq.trans ((applySwaps_take_succ_congr ts htc₂ hrc₂ hr₂).trans hc2.symm)
        have hp1' : p₁ = ts[t₁.1] := hts₁.symm.trans (congrArg (fun t : Fin ts.length => ts[t.1]) htc₁)
        have hp2' : p₂ = ts[t₂.1] := hts₂.symm.trans (congrArg (fun t : Fin ts.length => ts[t.1]) htc₂)
        have h_eq_t : reachL ts hend hlen hn2 c₁ p₁ = reachL ts hend hlen hn2 c₂ p₂ := by
          subst hc1' hc2'; simp [hp1', hp2', heq]
        exact htc₁.symm.trans (h_eq_t.trans htc₂)
      have hsub : F.image (fun t : Fin ts.length => ts[t.1]) ⊆ Finset.Icc (n - 1 - c.1) (k - 1) := by
        intro r hr
        obtain ⟨t, htF, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨ht_f, _, _, _, _, _, _, _, hpc_ge⟩ := hF_prop t htF
        have hts_lt := (Finset.mem_filter.mp ht_f).2
        exact Finset.mem_Icc.mpr ⟨hpc_ge, by omega⟩
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc]; omega)
    have h_take_ge : c.1 - (n - k) ≤ (l.take idx.1).count false := by
      rw [← list_count_take_eq_card]
      have hinj : ∀ c' ∈ Finset.Ico (n - k) c.1,
          ∃ j : Fin l.length, j.1 < idx.1 ∧ l[j.1] = false ∧
            ∃ (hc'_lt : c' < n) (hc'_nk : n - k ≤ c'),
              sortedTimes[j.1]'(hl_len ▸ j.2) = libC_fin hk0 hk ts hend hlen ⟨c', hc'_lt⟩ hc'_nk := by
        intro c' hc'
        have hc'_mem := Finset.mem_Ico.mp hc'
        have hc'_lt : c' < n := by omega
        let cFin : Fin n := ⟨c', hc'_lt⟩
        have hcFin : n - k ≤ cFin.1 := hc'_mem.1
        obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp (hlibC_mem cFin hcFin)
        let jFin : Fin l.length := ⟨j, hl_len ▸ hj_len⟩
        have hj_lt : jFin.1 < idx.1 := by
          by_contra hge
          have hj_ge : idx.1 ≤ jFin.1 := not_lt.mp hge
          have hlt_time : libTimeC hk0 hk ts hend hlen cFin hcFin < libTimeC hk0 hk ts hend hlen c hc_nk :=
            libTimeC_mono hk0 hk ts hend hlen hconf0 hcFin hc_nk (Fin.lt_def.mpr hc'_mem.2)
          rcases eq_or_lt_of_le hj_ge with heq | hgt
          · have h_eq_c : libC_fin hk0 hk ts hend hlen cFin hcFin = libC_fin hk0 hk ts hend hlen c hc_nk :=
              hj_eq.symm.trans ((getElem_fin_congr hl_len (Fin.ext heq.symm)).trans hidx_c)
            have h_eq_val : libTimeC hk0 hk ts hend hlen cFin hcFin = libTimeC hk0 hk ts hend hlen c hc_nk :=
              congrArg Fin.val h_eq_c
            omega
          · have hst := hsort_lt idx.1 jFin.1 (hl_len ▸ idx.2) (hl_len ▸ jFin.2) hgt
            have hst' : (sortedTimes[idx.1]'(hl_len ▸ idx.2)).1 < (sortedTimes[jFin.1]'(hl_len ▸ jFin.2)).1 := hst
            rw [hidx_c, hj_eq] at hst'
            have hst'' : libTimeC hk0 hk ts hend hlen c hc_nk < libTimeC hk0 hk ts hend hlen cFin hcFin := hst'
            omega
        have hl_j : l[jFin.1] = false := by
          have h1 : ∀ (l' : List Bool) (h : l = l') (hi1 : jFin.1 < l.length) (hi2 : jFin.1 < l'.length),
              l[jFin.1]'hi1 = l'[jFin.1]'hi2 := by intro l' h _ _; subst h; rfl
          rw [h1 _ hl_def jFin.2 (by rw [List.length_map, ← hl_len]; exact jFin.2), List.getElem_map]
          have hts_c : ts[(libC_fin hk0 hk ts hend hlen cFin hcFin).1] = n - k - 1 :=
            (libTimeC_spec hk0 hk ts hend hlen cFin hcFin).2.2.2.2.1
          have h_ts_j : ts[(sortedTimes[j]'hj_len).1] = ts[(libC_fin hk0 hk ts hend hlen cFin hcFin).1] :=
            congrArg (fun t : Fin ts.length => ts[t.1]) hj_eq
          change decide (ts[(sortedTimes[j]'hj_len).1] = k - 1) = false
          rw [h_ts_j, hts_c, decide_eq_false_iff_not]
          omega
        exact ⟨jFin, hj_lt, hl_j, hc'_lt, hc'_mem.1, hj_eq⟩
      have hcard_le : (Finset.Ico (n - k) c.1).card ≤
          (Finset.univ.filter fun j : Fin l.length => j.1 < idx.1 ∧ l[j.1] = false).card := by
        let f : ℕ → Fin l.length := fun c' =>
          if h : c' ∈ Finset.Ico (n - k) c.1 then (hinj c' h).choose
          else ⟨0, by rw [hl_len]; exact List.length_pos_of_mem (hlibC_mem c hc_nk)⟩
        have hf_eq : ∀ c' (h : c' ∈ Finset.Ico (n - k) c.1), f c' = (hinj c' h).choose :=
          fun c' h => by dsimp only [f]; split_ifs; rfl
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro c' hc'
          simp only [Finset.mem_coe] at hc'
          rw [hf_eq c' hc']
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(hinj c' hc').choose_spec.1, (hinj c' hc').choose_spec.2.1⟩
        · intro c₁ hc₁ c₂ hc₂ heq
          simp only [Finset.mem_coe] at hc₁ hc₂
          rw [hf_eq c₁ hc₁, hf_eq c₂ hc₂] at heq
          obtain ⟨_, _, hc1_lt, hc1_nk, h1⟩ := (hinj c₁ hc₁).choose_spec
          obtain ⟨_, _, hc2_lt, hc2_nk, h2⟩ := (hinj c₂ hc₂).choose_spec
          have heq_s := getElem_fin_congr hl_len heq
          have heq_val := congrArg Fin.val (h1.symm.trans (heq_s.trans h2))
          have := libTimeC_inj hk0 hk ts hend hlen hc1_nk hc2_nk heq_val
          exact congrArg Fin.val this
      simp only [Nat.card_Ico] at hcard_le
      exact hcard_le
    omega
  · rw [← list_count_drop_eq_card]
    have hinj_a : ∀ t ∈ F, ∃ j : Fin l.length, idx.1 + 1 ≤ j.1 ∧ l[j.1] = true ∧
        ∃ (a : Fin n) (ha : a.1 < k), sortedTimes[j.1]'(hl_len ▸ j.2) = libA_fin hk ts hend hlen a ha ∧
          ∃ hr : ts[t.1] + 1 < n,
            a = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t.1) ⟨ts[t.1], by omega⟩ ∧
            c = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t.1) ⟨ts[t.1] + 1, hr⟩ := by
      intro t ht
      obtain ⟨_, a, ha, hr, ha_eq, hc_eq, hlibC_lt, ht_le_libA, _⟩ := hF_prop t ht
      obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp (hlibA_mem a ha)
      let jFin : Fin l.length := ⟨j, hl_len ▸ hj_len⟩
      have hj_ge : idx.1 + 1 ≤ jFin.1 := by
        by_contra hle
        have hj_le : jFin.1 ≤ idx.1 := not_lt.mp hle
        rcases eq_or_lt_of_le hj_le with heq | hlt
        · have h_eq_ac : libA_fin hk ts hend hlen a ha = libC_fin hk0 hk ts hend hlen c hc_nk :=
            hj_eq.symm.trans ((getElem_fin_congr hl_len (Fin.ext heq)).trans hidx_c)
          exact libTimeA_ne_libTimeC hk0 hk ts hend hlen a ha c hc_nk (congrArg Fin.val h_eq_ac)
        · have hst := hsort_lt jFin.1 idx.1 (hl_len ▸ jFin.2) (hl_len ▸ idx.2) hlt
          have hst' : (sortedTimes[jFin.1]'(hl_len ▸ jFin.2)).1 < (sortedTimes[idx.1]'(hl_len ▸ idx.2)).1 := hst
          rw [hj_eq, hidx_c] at hst'
          have hst'' : libTimeA hk ts hend hlen a ha < libTimeC hk0 hk ts hend hlen c hc_nk := hst'
          omega
      have hl_j : l[jFin.1] = true := by
        have h1 : ∀ (l' : List Bool) (h : l = l') (hi1 : jFin.1 < l.length) (hi2 : jFin.1 < l'.length),
            l[jFin.1]'hi1 = l'[jFin.1]'hi2 := by intro l' h _ _; subst h; rfl
        rw [h1 _ hl_def jFin.2 (by rw [List.length_map, ← hl_len]; exact jFin.2), List.getElem_map]
        simp only [jFin, hj_eq, decide_eq_true_eq]
        exact (libTimeA_spec hk ts hend hlen a ha).2.2.2.2.1
      exact ⟨jFin, hj_ge, hl_j, a, ha, hj_eq, hr, ha_eq, hc_eq⟩
    let f : Fin ts.length → Fin l.length := fun t =>
      if h : t ∈ F then (hinj_a t h).choose
      else ⟨0, by rw [hl_len]; exact List.length_pos_of_mem (hlibC_mem c hc_nk)⟩
    have hf_eq : ∀ t (h : t ∈ F), f t = (hinj_a t h).choose :=
      fun t h => by dsimp only [f]; split_ifs; rfl
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe] at ht
      rw [hf_eq t ht]
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hinj_a t ht).choose_spec.1, (hinj_a t ht).choose_spec.2.1⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe] at ht₁ ht₂
      rw [hf_eq t₁ ht₁, hf_eq t₂ ht₂] at heq
      obtain ⟨_, _, a₁, ha₁, hj1, hr₁, ha1_eq, hc1_eq⟩ := (hinj_a t₁ ht₁).choose_spec
      obtain ⟨_, _, a₂, ha₂, hj2, hr₂, ha2_eq, hc2_eq⟩ := (hinj_a t₂ ht₂).choose_spec
      have heq_s := getElem_fin_congr hl_len heq
      have heq_val := congrArg Fin.val (hj1.symm.trans (heq_s.trans hj2))
      have ha_eq : a₁ = a₂ := libTimeA_inj hk ts hend hlen ha₁ ha₂ heq_val
      by_contra hne
      have hne' : t₁.1 ≠ t₂.1 := fun h => hne (Fin.ext h)
      have hsw := swappedPair_injective n ts hend hlen t₁.2 t₂.2 hne' hr₁ hr₂
      apply hsw
      exact Prod.ext (ha1_eq.symm.trans (ha_eq.trans ha2_eq)) (hc1_eq.symm.trans hc2_eq)

private lemma fiber_ge_aux {n k : ℕ} (hk0 : 0 < k) (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2) (hn2 : 2 ≤ n)
    (hconf0 : confinedCount n k ts = 0)
    (sortedTimes : List (Fin ts.length))
    (hsort_lt : ∀ i j (hi : i < sortedTimes.length) (hj : j < sortedTimes.length),
      i < j → sortedTimes[i] < sortedTimes[j])
    (hlibA_mem : ∀ a (ha : a.1 < k), libA_fin hk ts hend hlen a ha ∈ sortedTimes)
    (hlibC_mem : ∀ c (hc : n - k ≤ c.1), libC_fin hk0 hk ts hend hlen c hc ∈ sortedTimes)
    (h_in_libTimes : ∀ t ∈ sortedTimes,
      (∃ (a : Fin n) (ha : a.1 < k), t = libA_fin hk ts hend hlen a ha) ∨
      (∃ (c : Fin n) (hc : n - k ≤ c.1), t = libC_fin hk0 hk ts hend hlen c hc))
    (l : List Bool) (hl_len : l.length = sortedTimes.length)
    (hl_def : l = sortedTimes.map fun t => decide (ts[t.1] = k - 1))
    (idx : Fin l.length) (hl_t : l[idx.1] = true) :
    ((SA_set (k := k) ts hend hlen hn2 ∩ SC_set (k := k) ts hend hlen hn2).filter fun t => n - 1 - k ≤ ts[t.1] ∧
      ∃ (a : Fin n) (ha : a.1 < k), sortedTimes[idx.1]'(hl_len ▸ idx.2) = libA_fin hk ts hend hlen a ha ∧
        ∃ hr : ts[t.1] + 1 < n, a = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t.1) ⟨ts[t.1], by omega⟩).card
    ≤ libTerm l idx.1 := by
  classical
  have h_map_ge := map_ge_aux hk0 hk ts hend hlen hn2 sortedTimes hlibA_mem l hl_len hl_def
  simp only [libTerm, idx.2, dite_eq_left, hl_t, Bool.not_true, le_min_iff]
  have hmem_lib : sortedTimes[idx.1]'(hl_len ▸ idx.2) ∈ sortedTimes := List.getElem_mem _
  have ha_ex : ∃ (a : Fin n) (ha : a.1 < k), sortedTimes[idx.1]'(hl_len ▸ idx.2) = libA_fin hk ts hend hlen a ha := by
    rcases h_in_libTimes _ hmem_lib with ⟨a, ha, heq⟩ | ⟨c, hc, heq⟩
    · exact ⟨a, ha, heq⟩
    · exfalso
      have h_get : l[idx.1] = decide (ts[(sortedTimes[idx.1]'(hl_len ▸ idx.2)).1] = k - 1) := by
        have h1 : ∀ (l' : List Bool) (h : l = l') (hi1 : idx.1 < l.length) (hi2 : idx.1 < l'.length),
            l[idx.1]'hi1 = l'[idx.1]'hi2 := by intro l' h _ _; subst h; rfl
        rw [h1 _ hl_def idx.2 (by rw [List.length_map, ← hl_len]; exact idx.2), List.getElem_map]
      have h_eq' : decide (ts[(sortedTimes[idx.1]'(hl_len ▸ idx.2)).1] = k - 1) =
          decide (ts[(libC_fin hk0 hk ts hend hlen c hc).1] = k - 1) :=
        congrArg (fun t : Fin ts.length => decide (ts[t.1] = k - 1)) heq
      have htc : ts[(libC_fin hk0 hk ts hend hlen c hc).1] = n - k - 1 :=
        (libTimeC_spec hk0 hk ts hend hlen c hc).2.2.2.2.1
      have hne : n - k - 1 ≠ k - 1 := by omega
      have h_bad : (true : Bool) = false := hl_t.symm.trans (h_get.trans (h_eq'.trans (by simp [htc, hne]))); cases h_bad
  obtain ⟨a, ha_k, hidx_a⟩ := ha_ex
  set F := (SA_set (k := k) ts hend hlen hn2 ∩ SC_set (k := k) ts hend hlen hn2).filter fun t => n - 1 - k ≤ ts[t.1] ∧
    ∃ (a' : Fin n) (ha' : a'.1 < k), sortedTimes[idx.1]'(hl_len ▸ idx.2) = libA_fin hk ts hend hlen a' ha' ∧
      ∃ hr : ts[t.1] + 1 < n, a' = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t.1) ⟨ts[t.1], by omega⟩
  have hF_prop : ∀ t ∈ F, t ∈ (SA_set (k := k) ts hend hlen hn2 ∩ SC_set (k := k) ts hend hlen hn2).filter (fun t => n - 1 - k ≤ ts[t.1]) ∧
      ∃ (c : Fin n) (hc : n - k ≤ c.1) (hr : ts[t.1] + 1 < n),
        a = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t.1) ⟨ts[t.1], by omega⟩ ∧
        c = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t.1) ⟨ts[t.1] + 1, hr⟩ ∧
        libTimeA hk ts hend hlen a ha_k < t.1 ∧
        t.1 ≤ libTimeC hk0 hk ts hend hlen c hc ∧
        ts[t.1] ≤ n - 2 - a.1 := by
    intro t ht
    obtain ⟨ht_inter, hts_ge, a', ha', hidx_a', hr', ha'_eq⟩ := Finset.mem_filter.mp ht
    have ha_eq' : a = a' := libTimeA_inj hk ts hend hlen ha_k ha'
      (congrArg Fin.val (hidx_a.symm.trans hidx_a'))
    subst ha_eq'
    obtain ⟨_, _, a'', _, c, hc_nk, _, ha''_eq, hc_eq, _, hlibA_lt, ht_le_libC, hpa_le⟩ :=
      h_map_ge t (Finset.mem_filter.mpr ⟨ht_inter, hts_ge⟩)
    have ha_eq'' : a = a'' := by rw [ha'_eq, ha''_eq]
    subst ha_eq''
    exact ⟨Finset.mem_filter.mpr ⟨ht_inter, hts_ge⟩, c, hc_nk, hr', ha'_eq, hc_eq, hlibA_lt, ht_le_libC, hpa_le⟩
  constructor
  · have hF_le : F.card ≤ k - a.1 := by
      have hinj : Set.InjOn (fun t : Fin ts.length => ts[t.1]) F := by
        intro t₁ ht₁ t₂ ht₂ heq
        obtain ⟨ht1_f, _, _, hr₁, ha1, _, _, _, _⟩ := hF_prop t₁ ht₁
        obtain ⟨ht2_f, _, _, hr₂, ha2, _, _, _, _⟩ := hF_prop t₂ ht₂
        have ht1_A := (Finset.mem_inter.mp (Finset.mem_filter.mp ht1_f).1).1
        have ht2_A := (Finset.mem_inter.mp (Finset.mem_filter.mp ht2_f).1).1
        obtain ⟨⟨a₁, p₁⟩, hap₁, hta₁⟩ := Finset.mem_image.mp ht1_A
        obtain ⟨⟨a₂, p₂⟩, hap₂, hta₂⟩ := Finset.mem_image.mp ht2_A
        have hva₁ : a₁.1 < p₁ ∧ p₁ ≤ n - 1 - a₁.1 := by
          simp only [Finset.mem_sigma, Finset.mem_union, Finset.mem_Icc] at hap₁
          rcases hap₁.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        have hva₂ : a₂.1 < p₂ ∧ p₂ ≤ n - 1 - a₂.1 := by
          simp only [Finset.mem_sigma, Finset.mem_union, Finset.mem_Icc] at hap₂
          rcases hap₂.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        obtain ⟨_, _, hts₁, hra₁, ha₁_eq⟩ := reachR_spec ts hend hlen hn2 a₁ p₁ hva₁
        obtain ⟨_, _, hts₂, hra₂, ha₂_eq⟩ := reachR_spec ts hend hlen hn2 a₂ p₂ hva₂
        dsimp only at hta₁ hta₂
        have ha1' : a₁ = a := ha₁_eq.trans ((applySwaps_take_congr ts hta₁ (by omega) (by omega)).trans ha1.symm)
        have ha2' : a₂ = a := ha₂_eq.trans ((applySwaps_take_congr ts hta₂ (by omega) (by omega)).trans ha2.symm)
        have hts_eq₁ : ts[(reachR ts hend hlen hn2 a₁ p₁).1] = ts[t₁.1] := congrArg (fun t : Fin ts.length => ts[t.1]) hta₁
        have hts_eq₂ : ts[(reachR ts hend hlen hn2 a₂ p₂).1] = ts[t₂.1] := congrArg (fun t : Fin ts.length => ts[t.1]) hta₂
        have hp1' : p₁ = ts[t₁.1] + 1 := by omega
        have hp2' : p₂ = ts[t₂.1] + 1 := by omega
        have h_eq_t : reachR ts hend hlen hn2 a₁ p₁ = reachR ts hend hlen hn2 a₂ p₂ := by
          subst ha1' ha2'; simp [hp1', hp2', heq]
        exact hta₁.symm.trans (h_eq_t.trans hta₂)
      have hsub : F.image (fun t : Fin ts.length => ts[t.1]) ⊆ Finset.Icc (n - 1 - k) (n - 2 - a.1) := by
        intro r hr
        obtain ⟨t, htF, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨ht_f, _, _, _, _, _, _, _, hpa_le⟩ := hF_prop t htF
        have hts_ge := (Finset.mem_filter.mp ht_f).2
        exact Finset.mem_Icc.mpr ⟨hts_ge, hpa_le⟩
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc]; omega)
    have h_take_ge : k - 1 - a.1 ≤ (l.take idx.1).count true := by
      rw [← list_count_take_eq_card]
      have hinj : ∀ a' ∈ Finset.Ico (a.1 + 1) k,
          ∃ j : Fin l.length, j.1 < idx.1 ∧ l[j.1] = true ∧
            ∃ (ha'_lt : a' < n) (ha'_k : a' < k),
              sortedTimes[j.1]'(hl_len ▸ j.2) = libA_fin hk ts hend hlen ⟨a', ha'_lt⟩ ha'_k := by
        intro a' ha'
        have ha'_mem := Finset.mem_Ico.mp ha'
        have ha'_lt : a' < n := by omega
        let aFin : Fin n := ⟨a', ha'_lt⟩
        have haFin : aFin.1 < k := ha'_mem.2
        obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp (hlibA_mem aFin haFin)
        let jFin : Fin l.length := ⟨j, hl_len ▸ hj_len⟩
        have hj_lt : jFin.1 < idx.1 := by
          by_contra hge
          have hj_ge : idx.1 ≤ jFin.1 := not_lt.mp hge
          have hlt_time : libTimeA hk ts hend hlen aFin haFin < libTimeA hk ts hend hlen a ha_k :=
            libTimeA_mono hk ts hend hlen hconf0 ha_k haFin (Fin.lt_def.mpr ha'_mem.1)
          rcases eq_or_lt_of_le hj_ge with heq | hgt
          · have h_eq_a : libA_fin hk ts hend hlen aFin haFin = libA_fin hk ts hend hlen a ha_k :=
              hj_eq.symm.trans ((getElem_fin_congr hl_len (Fin.ext heq.symm)).trans hidx_a)
            have h_eq_val : libTimeA hk ts hend hlen aFin haFin = libTimeA hk ts hend hlen a ha_k :=
              congrArg Fin.val h_eq_a
            omega
          · have hst := hsort_lt idx.1 jFin.1 (hl_len ▸ idx.2) (hl_len ▸ jFin.2) hgt
            have hst' : (sortedTimes[idx.1]'(hl_len ▸ idx.2)).1 < (sortedTimes[jFin.1]'(hl_len ▸ jFin.2)).1 := hst
            rw [hidx_a, hj_eq] at hst'
            have hst'' : libTimeA hk ts hend hlen a ha_k < libTimeA hk ts hend hlen aFin haFin := hst'
            omega
        have hl_j : l[jFin.1] = true := by
          have h1 : ∀ (l' : List Bool) (h : l = l') (hi1 : jFin.1 < l.length) (hi2 : jFin.1 < l'.length),
              l[jFin.1]'hi1 = l'[jFin.1]'hi2 := by intro l' h _ _; subst h; rfl
          rw [h1 _ hl_def jFin.2 (by rw [List.length_map, ← hl_len]; exact jFin.2), List.getElem_map]
          simp only [jFin, hj_eq, decide_eq_true_eq]
          exact (libTimeA_spec hk ts hend hlen aFin haFin).2.2.2.2.1
        exact ⟨jFin, hj_lt, hl_j, ha'_lt, ha'_mem.2, hj_eq⟩
      have hcard_le : (Finset.Ico (a.1 + 1) k).card ≤
          (Finset.univ.filter fun j : Fin l.length => j.1 < idx.1 ∧ l[j.1] = true).card := by
        let f : ℕ → Fin l.length := fun a' =>
          if h : a' ∈ Finset.Ico (a.1 + 1) k then (hinj a' h).choose
          else ⟨0, by rw [hl_len]; exact List.length_pos_of_mem (hlibA_mem a ha_k)⟩
        have hf_eq : ∀ a' (h : a' ∈ Finset.Ico (a.1 + 1) k), f a' = (hinj a' h).choose :=
          fun a' h => by dsimp only [f]; split_ifs; rfl
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro a' ha'
          simp only [Finset.mem_coe] at ha'
          rw [hf_eq a' ha']
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(hinj a' ha').choose_spec.1, (hinj a' ha').choose_spec.2.1⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          simp only [Finset.mem_coe] at ha₁ ha₂
          rw [hf_eq a₁ ha₁, hf_eq a₂ ha₂] at heq
          obtain ⟨_, _, ha1_lt, ha1_k, h1⟩ := (hinj a₁ ha₁).choose_spec
          obtain ⟨_, _, ha2_lt, ha2_k, h2⟩ := (hinj a₂ ha₂).choose_spec
          have heq_s := getElem_fin_congr hl_len heq
          have heq_val := congrArg Fin.val (h1.symm.trans (heq_s.trans h2))
          have := libTimeA_inj hk ts hend hlen ha1_k ha2_k heq_val
          exact congrArg Fin.val this
      simp only [Nat.card_Ico] at hcard_le
      omega
    omega
  · rw [← list_count_drop_eq_card]
    have hinj_c : ∀ t ∈ F, ∃ j : Fin l.length, idx.1 + 1 ≤ j.1 ∧ l[j.1] = false ∧
        ∃ (c : Fin n) (hc : n - k ≤ c.1), sortedTimes[j.1]'(hl_len ▸ j.2) = libC_fin hk0 hk ts hend hlen c hc ∧
          ∃ hr : ts[t.1] + 1 < n,
            a = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t.1) ⟨ts[t.1], by omega⟩ ∧
            c = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t.1) ⟨ts[t.1] + 1, hr⟩ := by
      intro t ht
      obtain ⟨_, c, hc, hr, ha_eq, hc_eq, hlibA_lt, ht_le_libC, _⟩ := hF_prop t ht
      obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp (hlibC_mem c hc)
      let jFin : Fin l.length := ⟨j, hl_len ▸ hj_len⟩
      have hj_ge : idx.1 + 1 ≤ jFin.1 := by
        by_contra hle
        have hj_le : jFin.1 ≤ idx.1 := not_lt.mp hle
        rcases eq_or_lt_of_le hj_le with heq | hlt
        · have h_eq_ca : libC_fin hk0 hk ts hend hlen c hc = libA_fin hk ts hend hlen a ha_k :=
            hj_eq.symm.trans ((getElem_fin_congr hl_len (Fin.ext heq)).trans hidx_a)
          exact libTimeA_ne_libTimeC hk0 hk ts hend hlen a ha_k c hc (congrArg Fin.val h_eq_ca).symm
        · have hst := hsort_lt jFin.1 idx.1 (hl_len ▸ jFin.2) (hl_len ▸ idx.2) hlt
          have hst' : (sortedTimes[jFin.1]'(hl_len ▸ jFin.2)).1 < (sortedTimes[idx.1]'(hl_len ▸ idx.2)).1 := hst
          rw [hj_eq, hidx_a] at hst'
          have hst'' : libTimeC hk0 hk ts hend hlen c hc < libTimeA hk ts hend hlen a ha_k := hst'
          omega
      have hl_j : l[jFin.1] = false := by
        have h1 : ∀ (l' : List Bool) (h : l = l') (hi1 : jFin.1 < l.length) (hi2 : jFin.1 < l'.length),
            l[jFin.1]'hi1 = l'[jFin.1]'hi2 := by intro l' h _ _; subst h; rfl
        rw [h1 _ hl_def jFin.2 (by rw [List.length_map, ← hl_len]; exact jFin.2), List.getElem_map]
        have hts_c : ts[(libC_fin hk0 hk ts hend hlen c hc).1] = n - k - 1 :=
          (libTimeC_spec hk0 hk ts hend hlen c hc).2.2.2.2.1
        have h_ts_j : ts[(sortedTimes[j]'hj_len).1] = ts[(libC_fin hk0 hk ts hend hlen c hc).1] :=
          congrArg (fun t : Fin ts.length => ts[t.1]) hj_eq
        change decide (ts[(sortedTimes[j]'hj_len).1] = k - 1) = false
        rw [h_ts_j, hts_c, decide_eq_false_iff_not]
        omega
      exact ⟨jFin, hj_ge, hl_j, c, hc, hj_eq, hr, ha_eq, hc_eq⟩
    let f : Fin ts.length → Fin l.length := fun t =>
      if h : t ∈ F then (hinj_c t h).choose
      else ⟨0, by rw [hl_len]; exact List.length_pos_of_mem (hlibA_mem a ha_k)⟩
    have hf_eq : ∀ t (h : t ∈ F), f t = (hinj_c t h).choose :=
      fun t h => by dsimp only [f]; split_ifs; rfl
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe] at ht
      rw [hf_eq t ht]
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hinj_c t ht).choose_spec.1, (hinj_c t ht).choose_spec.2.1⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe] at ht₁ ht₂
      rw [hf_eq t₁ ht₁, hf_eq t₂ ht₂] at heq
      obtain ⟨_, _, c₁, hc₁, hj1, hr₁, ha1_eq, hc1_eq⟩ := (hinj_c t₁ ht₁).choose_spec
      obtain ⟨_, _, c₂, hc₂, hj2, hr₂, ha2_eq, hc2_eq⟩ := (hinj_c t₂ ht₂).choose_spec
      have heq_s := getElem_fin_congr hl_len heq
      have heq_val := congrArg Fin.val (hj1.symm.trans (heq_s.trans hj2))
      have hc_eq : c₁ = c₂ := libTimeC_inj hk0 hk ts hend hlen hc₁ hc₂ heq_val
      by_contra hne
      have hne' : t₁.1 ≠ t₂.1 := fun h => hne (Fin.ext h)
      have hsw := swappedPair_injective n ts hend hlen t₁.2 t₂.2 hne' hr₁ hr₂
      apply hsw
      exact Prod.ext (ha1_eq.symm.trans ha2_eq) (hc1_eq.symm.trans (hc_eq.trans hc2_eq))

lemma unconfined_critical_bound (n k : ℕ) (hk0 : 0 < k) (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2)
    (hconf0 : confinedCount n k ts = 0) :
    3 * (k * (k + 1) / 2) ≤ criticalCount n k ts := by
  classical
  have hn2 : 2 ≤ n := by omega
  let S_A := SA_set (k := k) ts hend hlen hn2
  let S_C := SC_set (k := k) ts hend hlen hn2
  have hSA_card : S_A.card = k * (k + 1) := SA_set_card hk ts hend hlen hn2
  have hSC_card : S_C.card = k * (k + 1) := SC_set_card hk ts hend hlen hn2
  have hSA_crit := SA_set_crit (k := k) hk ts hend hlen hn2
  have hSC_crit := SC_set_crit (k := k) hk ts hend hlen hn2
  let libTimes : Finset (Fin ts.length) :=
    (Finset.univ.filter fun a : Fin n => a.1 < k).attach.image
      (fun a : {x : Fin n // x ∈ Finset.univ.filter fun a : Fin n => a.1 < k} =>
        libA_fin hk ts hend hlen a.1 (Finset.mem_filter.mp a.2).2) ∪
    (Finset.univ.filter fun c : Fin n => n - k ≤ c.1).attach.image
      (fun c : {x : Fin n // x ∈ Finset.univ.filter fun c : Fin n => n - k ≤ c.1} =>
        libC_fin hk0 hk ts hend hlen c.1 (Finset.mem_filter.mp c.2).2)
  let sortedTimes : List (Fin ts.length) := libTimes.sort (· ≤ ·)
  let l : List Bool := sortedTimes.map fun t => decide (ts[t.1] = k - 1)
  have hl_len : l.length = sortedTimes.length := List.length_map _
  have hsort_nodup : sortedTimes.Nodup := Finset.sort_nodup _ _
  have hsort_sorted : sortedTimes.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hsort_mem : ∀ x, x ∈ sortedTimes ↔ x ∈ libTimes := fun x => Finset.mem_sort _
  have hlibA_mem : ∀ a (ha : a.1 < k), libA_fin hk ts hend hlen a ha ∈ sortedTimes := by
    intro a ha; rw [hsort_mem]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩, Finset.mem_attach _ _, rfl⟩)
  have hlibC_mem : ∀ c (hc : n - k ≤ c.1), libC_fin hk0 hk ts hend hlen c hc ∈ sortedTimes := by
    intro c hc; rw [hsort_mem]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩, Finset.mem_attach _ _, rfl⟩)
  have h_in_libTimes : ∀ t ∈ libTimes,
      (∃ (a : Fin n) (ha : a.1 < k), t = libA_fin hk ts hend hlen a ha) ∨
      (∃ (c : Fin n) (hc : n - k ≤ c.1), t = libC_fin hk0 hk ts hend hlen c hc) := by
    intro t ht
    rcases Finset.mem_union.mp ht with hA | hC
    · obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hA
      exact Or.inl ⟨a, (Finset.mem_filter.mp ha).2, rfl⟩
    · obtain ⟨⟨c, hc⟩, _, rfl⟩ := Finset.mem_image.mp hC
      exact Or.inr ⟨c, (Finset.mem_filter.mp hc).2, rfl⟩
  have hl_count_t : l.count true = k := by
    rw [list_count_map_eq_filter]
    have hfilt : (sortedTimes.filter fun t => decide (decide (ts[t.1] = k - 1) = true)).toFinset =
        (Finset.univ.filter fun a : Fin n => a.1 < k).attach.image
          (fun a : {x : Fin n // x ∈ Finset.univ.filter fun a : Fin n => a.1 < k} =>
            libA_fin hk ts hend hlen a.1 (Finset.mem_filter.mp a.2).2) := by
      ext t
      simp only [List.mem_toFinset, List.mem_filter, hsort_mem, decide_eq_true_eq,
        Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter,
        Finset.mem_univ]
      constructor
      · rintro ⟨ht_lib, hts⟩
        rcases h_in_libTimes t ht_lib with ⟨a, ha, rfl⟩ | ⟨c, hc, rfl⟩
        · exact ⟨a, ha, rfl⟩
        · obtain ⟨_, _, _, _, hts_c, _⟩ := libTimeC_spec hk0 hk ts hend hlen c hc
          change ts[libTimeC hk0 hk ts hend hlen c hc] = k - 1 at hts
          omega
      · rintro ⟨a, ha, rfl⟩
        refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
        exact (libTimeA_spec hk ts hend hlen a ha).2.2.2.2.1
    have hnd : (sortedTimes.filter fun t => decide (decide (ts[t.1] = k - 1) = true)).Nodup :=
      hsort_nodup.filter _
    rw [← List.toFinset_card_of_nodup hnd, hfilt, Finset.card_image_of_injOn]
    · simp only [Finset.card_attach]
      refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_ |>.trans (Finset.card_range k)
      · intro a ha; exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
      · intro a₁ _ a₂ _ h; exact Fin.ext h
      · intro j hj; exact ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩
    · intro ⟨a₁, ha₁⟩ _ ⟨a₂, ha₂⟩ _ heq
      exact Subtype.ext (libTimeA_inj hk ts hend hlen (Finset.mem_filter.mp ha₁).2
        (Finset.mem_filter.mp ha₂).2 (congrArg Fin.val heq))
  have hl_count_f : l.count false = k := by
    rw [list_count_map_eq_filter]
    have hfilt : (sortedTimes.filter fun t => decide (decide (ts[t.1] = k - 1) = false)).toFinset =
        (Finset.univ.filter fun c : Fin n => n - k ≤ c.1).attach.image
          (fun c : {x : Fin n // x ∈ Finset.univ.filter fun c : Fin n => n - k ≤ c.1} =>
            libC_fin hk0 hk ts hend hlen c.1 (Finset.mem_filter.mp c.2).2) := by
      ext t
      simp only [List.mem_toFinset, List.mem_filter, hsort_mem, decide_eq_true_eq,
        decide_eq_false_iff_not, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro ⟨ht_lib, hts⟩
        rcases h_in_libTimes t ht_lib with ⟨a, ha, rfl⟩ | ⟨c, hc, rfl⟩
        · exfalso; apply hts; exact (libTimeA_spec hk ts hend hlen a ha).2.2.2.2.1
        · exact ⟨c, hc, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
        obtain ⟨_, _, _, _, hts_c, _⟩ := libTimeC_spec hk0 hk ts hend hlen c hc
        change ts[libTimeC hk0 hk ts hend hlen c hc] ≠ k - 1
        omega
    have hnd : (sortedTimes.filter fun t => decide (decide (ts[t.1] = k - 1) = false)).Nodup :=
      hsort_nodup.filter _
    rw [← List.toFinset_card_of_nodup hnd, hfilt, Finset.card_image_of_injOn]
    · simp only [Finset.card_attach]
      refine Finset.card_bij (fun c _ => c.1 - (n - k)) ?_ ?_ ?_ |>.trans (Finset.card_range k)
      · intro c hc; have := (Finset.mem_filter.mp hc).2; exact Finset.mem_range.mpr (by omega)
      · intro c₁ hc₁ c₂ hc₂ h
        have := (Finset.mem_filter.mp hc₁).2
        have := (Finset.mem_filter.mp hc₂).2
        exact Fin.ext (by omega)
      · intro j hj; have hj' := Finset.mem_range.mp hj
        exact ⟨⟨n - k + j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by simp⟩
    · intro ⟨c₁, hc₁⟩ _ ⟨c₂, hc₂⟩ _ heq
      exact Subtype.ext (libTimeC_inj hk0 hk ts hend hlen (Finset.mem_filter.mp hc₁).2
        (Finset.mem_filter.mp hc₂).2 (congrArg Fin.val heq))
  have hinter_le : (S_A ∩ S_C).card ≤ ∑ idx : Fin l.length, libTerm l idx.1 := by
    have h_part : S_A ∩ S_C =
        ((S_A ∩ S_C).filter fun t => ts[t.1] < k) ∪
        ((S_A ∩ S_C).filter fun t => n - 1 - k ≤ ts[t.1]) := by
      ext t
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ht
        have hcrit := hSA_crit t (Finset.mem_inter.mp ht).1
        simp only [isCritical, decide_eq_true_eq] at hcrit
        rcases hcrit with h | h
        · left; exact ⟨ht, h⟩
        · right; exact ⟨ht, h⟩
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    have h_disj : Disjoint ((S_A ∩ S_C).filter fun t => ts[t.1] < k)
        ((S_A ∩ S_C).filter fun t => n - 1 - k ≤ ts[t.1]) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have h_map_lt := map_lt_aux hk0 hk ts hend hlen hn2 sortedTimes hlibC_mem l hl_len rfl
    have h_map_ge := map_ge_aux hk0 hk ts hend hlen hn2 sortedTimes hlibA_mem l hl_len rfl
    have hsort_lt : ∀ i j (hi : i < sortedTimes.length) (hj : j < sortedTimes.length),
        i < j → sortedTimes[i] < sortedTimes[j] :=
      fun _ _ hi hj hij => sort_lt_of_nodup sortedTimes hsort_nodup hsort_sorted hi hj hij
    have h_in_sorted : ∀ t ∈ sortedTimes,
        (∃ (a : Fin n) (ha : a.1 < k), t = libA_fin hk ts hend hlen a ha) ∨
        (∃ (c : Fin n) (hc : n - k ≤ c.1), t = libC_fin hk0 hk ts hend hlen c hc) :=
      fun t ht => h_in_libTimes t ((hsort_mem t).mp ht)
    have h_fiber_lt := fiber_lt_aux hk0 hk ts hend hlen hn2 hconf0 sortedTimes hsort_lt hlibA_mem hlibC_mem h_in_sorted l hl_len rfl
    have h_fiber_ge := fiber_ge_aux hk0 hk ts hend hlen hn2 hconf0 sortedTimes hsort_lt hlibA_mem hlibC_mem h_in_sorted l hl_len rfl
    have h_sum_lt : ((S_A ∩ S_C).filter fun t => ts[t.1] < k).card ≤
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin l.length => l[idx.1] = false), libTerm l idx.1 := by
      let F_of (idx : Fin l.length) : Finset (Fin ts.length) :=
        (S_A ∩ S_C).filter fun t => ts[t.1] < k ∧
          ∃ (c : Fin n) (hc : n - k ≤ c.1), sortedTimes[idx.1]'(hl_len ▸ idx.2) = libC_fin hk0 hk ts hend hlen c hc ∧
            ∃ hr : ts[t.1] + 1 < n, c = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t.1) ⟨ts[t.1] + 1, hr⟩
      have h_cov : (S_A ∩ S_C).filter (fun t => ts[t.1] < k) ⊆
          (Finset.univ.filter fun idx : Fin l.length => l[idx.1] = false).biUnion F_of := by
        intro t ht
        obtain ⟨idx, hl_f, _, _, c, hc, hr, _, hc_eq, hi_eq, _⟩ := h_map_lt t ht
        exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl_f⟩,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2, c, hc, hi_eq, hr, hc_eq⟩⟩
      exact (Finset.card_le_card h_cov).trans ((Finset.card_biUnion_le).trans
        (Finset.sum_le_sum fun idx hidx => h_fiber_lt idx (Finset.mem_filter.mp hidx).2))
    have h_sum_ge : ((S_A ∩ S_C).filter fun t => n - 1 - k ≤ ts[t.1]).card ≤
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin l.length => l[idx.1] = true), libTerm l idx.1 := by
      let G_of (idx : Fin l.length) : Finset (Fin ts.length) :=
        (S_A ∩ S_C).filter fun t => n - 1 - k ≤ ts[t.1] ∧
          ∃ (a : Fin n) (ha : a.1 < k), sortedTimes[idx.1]'(hl_len ▸ idx.2) = libA_fin hk ts hend hlen a ha ∧
            ∃ hr : ts[t.1] + 1 < n, a = applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t.1) ⟨ts[t.1], by omega⟩
      have h_cov : (S_A ∩ S_C).filter (fun t => n - 1 - k ≤ ts[t.1]) ⊆
          (Finset.univ.filter fun idx : Fin l.length => l[idx.1] = true).biUnion G_of := by
        intro t ht
        obtain ⟨idx, hl_t, a, ha, _, _, hr, ha_eq, _, hi_eq, _⟩ := h_map_ge t ht
        exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl_t⟩,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2, a, ha, hi_eq, hr, ha_eq⟩⟩
      exact (Finset.card_le_card h_cov).trans ((Finset.card_biUnion_le).trans
        (Finset.sum_le_sum fun idx hidx => h_fiber_ge idx (Finset.mem_filter.mp hidx).2))
    rw [h_part, Finset.card_union_of_disjoint h_disj]
    have h_split_sum : ∑ idx : Fin l.length, libTerm l idx.1 =
        (∑ idx ∈ Finset.univ.filter (fun idx : Fin l.length => l[idx.1] = false), libTerm l idx.1) +
        (∑ idx ∈ Finset.univ.filter (fun idx : Fin l.length => l[idx.1] = true), libTerm l idx.1) := by
      rw [← Finset.sum_union]
      · congr 1; ext idx; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases l[idx.1] <;> simp
      · rw [Finset.disjoint_left]; intro idx h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        rw [h1'] at h2'; cases h2'
    rw [h_split_sum]
    exact add_le_add h_sum_lt h_sum_ge
  have hlib_sum : ∑ idx : Fin l.length, libTerm l idx.1 = k * (k + 1) / 2 := by
    have hcongr : ∑ idx : Fin l.length, libTerm l idx.1 =
        ∑ idx : Fin l.length, min (1 + (l.take idx.1).count l[idx.1]) ((l.drop (idx.1 + 1)).count (!l[idx.1])) :=
      Finset.sum_congr rfl fun idx _ => by simp [libTerm, idx.2]
    rw [hcongr]
    exact liberation_sum l k hl_count_t hl_count_f
  have h_inter_bound : (S_A ∩ S_C).card ≤ k * (k + 1) / 2 := hlib_sum ▸ hinter_le
  have h_union_card : 3 * (k * (k + 1) / 2) ≤ (S_A ∪ S_C).card := by
    have h_ui := Finset.card_union_add_card_inter S_A S_C
    have h2 : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
    omega
  have h_crit_eq : criticalCount n k ts =
      (Finset.univ.filter fun t : Fin ts.length => isCritical n k ts[t.1] = true).card :=
    criticalCount_eq_card n k ts
  have h_sub_crit : S_A ∪ S_C ⊆ Finset.univ.filter fun t : Fin ts.length => isCritical n k ts[t.1] = true := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_union.mp ht with htA | htC
    · exact hSA_crit t htA
    · exact hSC_crit t htC
  exact h_union_card.trans ((Finset.card_le_card h_sub_crit).trans h_crit_eq.symm.le)

theorem allowable_critical_bound (n k : ℕ) (hk : 2 * k < n) (ts : List ℕ)
    (hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n)
    (hlen : ts.length = n * (n - 1) / 2) :
    3 * (k * (k + 1) / 2) ≤ criticalCount n k ts := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · obtain ⟨ts', hend', hlen', hcrit', hconf0⟩ := reduce_to_unconfined n k hk ts hend hlen
    rw [← hcrit']
    exact unconfined_critical_bound n k (Nat.pos_of_ne_zero hk0) hk ts' hend' hlen' hconf0

end AllowableSequence


section SlopeSweep

private abbrev Plane := ℝ × ℝ

private def orient (a b c : Plane) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private lemma orient_self_left (a b : Plane) : orient a b a = 0 := by
  simp only [orient]; ring

private lemma orient_self_right (a b : Plane) : orient a b b = 0 := by
  simp only [orient]; ring

private lemma orient_swap_ab (a b c : Plane) : orient b a c = -orient a b c := by
  simp only [orient]; ring

private lemma orient_ne_zero {a b c : Plane} (hab : a ≠ b)
    (hcol : ¬ Collinear ℝ ({a, b, c} : Set Plane)) : orient a b c ≠ 0 := by
  intro hd
  apply hcol
  have rep : ∃ t : ℝ, c = t • (b - a) + a := by
    unfold orient at hd
    by_cases h : b.1 - a.1 = 0
    · have h' : b.2 - a.2 ≠ 0 := by
        intro hz
        exact hab (Prod.ext (by linarith) (by linarith))
      refine ⟨(c.2 - a.2) / (b.2 - a.2), Prod.ext ?_ ?_⟩
      · change c.1 = _ / _ * (b.1 - a.1) + a.1
        rw [h, mul_zero, zero_add]
        rw [h, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hd
        linarith [hd.resolve_left h']
      · change c.2 = _ / _ * (b.2 - a.2) + a.2
        field_simp
        ring
    · refine ⟨(c.1 - a.1) / (b.1 - a.1), Prod.ext ?_ ?_⟩
      · change c.1 = _ / _ * (b.1 - a.1) + a.1
        field_simp
        ring
      · change c.2 = _ / _ * (b.2 - a.2) + a.2
        field_simp
        linarith only [hd]
  apply (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set Plane))).mpr
  refine ⟨b - a, fun z hz => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact rep

private noncomputable def leftCount {n : ℕ} (p : Fin n → Plane) (u v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : Fin n => 0 < orient (p u) (p v) (p w)).card

private noncomputable def directedLE {n : ℕ} (p : Fin n → Plane) (m : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun uv : Fin n × Fin n => uv.1 ≠ uv.2 ∧ leftCount p uv.1 uv.2 ≤ m).card

private lemma leftCount_swap {n : ℕ} (p : Fin n → Plane)
    (hgp : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    {u v : Fin n} (huv : u ≠ v) :
    leftCount p u v + leftCount p v u = n - 2 := by
  classical
  let S1 := Finset.univ.filter fun w : Fin n => 0 < orient (p u) (p v) (p w)
  let S2 := Finset.univ.filter fun w : Fin n => 0 < orient (p v) (p u) (p w)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 : 0 < orient (p u) (p v) (p w) := (Finset.mem_filter.mp hw1).2
    have h2 : 0 < orient (p v) (p u) (p w) := (Finset.mem_filter.mp hw2).2
    rw [orient_swap_ab] at h2
    linarith
  have hunion : S1 ∪ S2 = (Finset.univ : Finset (Fin n)) \ {u, v} := by
    ext w
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro (h | h)
      · refine ⟨?_, ?_⟩
        · rintro rfl; rw [orient_self_left] at h; exact lt_irrefl 0 h
        · rintro rfl; rw [orient_self_right] at h; exact lt_irrefl 0 h
      · refine ⟨?_, ?_⟩
        · rintro rfl; rw [orient_self_right] at h; exact lt_irrefl 0 h
        · rintro rfl; rw [orient_self_left] at h; exact lt_irrefl 0 h
    · rintro ⟨hwu, hwv⟩
      have hne := hgp u v w huv (Ne.symm hwu) (Ne.symm hwv)
      have hswap := orient_swap_ab (p u) (p v) (p w)
      rcases lt_or_gt_of_ne hne with h | h
      · right; linarith
      · left; exact h
  have hcard : (S1 ∪ S2).card = n - 2 := by
    rw [hunion, Finset.card_sdiff]
    simp only [Finset.card_univ, Fintype.card_fin, Finset.inter_univ, Finset.card_pair huv]
  change S1.card + S2.card = n - 2
  rw [← Finset.card_union_of_disjoint hdisj, hcard]

private lemma shear_distinct_x {n : ℕ} (p : Fin n → Plane) (hp : Function.Injective p) :
    ∃ c : ℝ, ∀ i j : Fin n, i ≠ j → (p i).1 + c * (p i).2 ≠ (p j).1 + c * (p j).2 := by
  classical
  let bad : Finset ℝ := Finset.univ.image fun uv : Fin n × Fin n =>
    if (p uv.1).2 = (p uv.2).2 then 0 else ((p uv.2).1 - (p uv.1).1) / ((p uv.1).2 - (p uv.2).2)
  have hc_ex : ∃ c : ℝ, c ∉ bad := by
    by_cases hne : bad.Nonempty
    · refine ⟨bad.max' hne + 1, fun hmem => ?_⟩
      have := Finset.le_max' bad _ hmem
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, by simp [hne]⟩
  obtain ⟨c, hc⟩ := hc_ex
  refine ⟨c, fun i j hij heq => ?_⟩
  by_cases hy : (p i).2 = (p j).2
  · have hx : (p i).1 = (p j).1 := by rw [hy] at heq; exact add_right_cancel heq
    exact hij (hp (Prod.ext hx hy))
  · have hmem : ((p j).1 - (p i).1) / ((p i).2 - (p j).2) ∈ bad := by
      refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
      simp [hy]
    have hc_eq : c = ((p j).1 - (p i).1) / ((p i).2 - (p j).2) := by
      have hne : (p i).2 - (p j).2 ≠ 0 := sub_ne_zero.mpr hy
      field_simp
      linarith
    rw [← hc_eq] at hmem
    exact hc hmem

private lemma exists_x_ordered {n : ℕ} (p : Fin n → Plane) (hp : GeneralPosition p) :
    ∃ (q : Fin n → Plane),
      (∀ i j : Fin n, i < j → (q i).1 < (q j).1) ∧
      (∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (q a) (q b) (q c) ≠ 0) ∧
      (∀ m : ℕ, directedLE q m = directedLE p m) := by
  classical
  obtain ⟨c, hc⟩ := shear_distinct_x p hp.1
  let q0 : Fin n → Plane := fun i => ((p i).1 + c * (p i).2, (p i).2)
  have hq0_orient : ∀ a b c : Fin n, orient (q0 a) (q0 b) (q0 c) = orient (p a) (p b) (p c) := by
    intro a b c; simp only [q0, orient]; ring
  have hq0_x : ∀ i j : Fin n, i ≠ j → (q0 i).1 ≠ (q0 j).1 := hc
  have : Std.Total (fun i j : Fin n => (q0 i).1 ≤ (q0 j).1) := ⟨fun i j => le_total _ _⟩
  have : IsTrans (Fin n) (fun i j : Fin n => (q0 i).1 ≤ (q0 j).1) := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
  have : Std.Antisymm (fun i j : Fin n => (q0 i).1 ≤ (q0 j).1) :=
    ⟨fun i j h1 h2 => by_contra fun hij => hc i j hij (le_antisymm h1 h2)⟩
  let sorted : List (Fin n) := (Finset.univ : Finset (Fin n)).sort (fun i j => (q0 i).1 ≤ (q0 j).1)
  have hnd : sorted.Nodup := Finset.sort_nodup _ _
  have hmem : ∀ i : Fin n, i ∈ sorted := fun i => (Finset.mem_sort _).mpr (Finset.mem_univ i)
  have hlen : sorted.length = n := by
    rw [← List.toFinset_card_of_nodup hnd]
    have : sorted.toFinset = Finset.univ := by ext x; simp [hmem x]
    rw [this, Finset.card_univ, Fintype.card_fin]
  have hbij : Function.Bijective (fun i : Fin n => sorted[i.1]'(hlen.symm ▸ i.2)) := by
    constructor
    · intro i j hij
      have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i.1, hlen.symm ▸ i.2⟩) (a₂ := ⟨j.1, hlen.symm ▸ j.2⟩) hij
      exact Fin.ext (@congrArg (Fin sorted.length) ℕ _ _ Fin.val this)
    · intro x
      obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp (hmem x)
      exact ⟨⟨k, hlen ▸ hk⟩, hkx⟩
  let v0 : Fin n ≃ Fin n := Equiv.ofBijective _ hbij
  let q : Fin n → Plane := fun i => q0 (v0 i)
  refine ⟨q, ?_, ?_, ?_⟩
  · intro i j hij
    have hsorted : sorted.Pairwise (fun i j => (q0 i).1 ≤ (q0 j).1) := Finset.pairwise_sort _ _
    have hle : (q i).1 ≤ (q j).1 :=
      (List.pairwise_iff_getElem.mp hsorted) i.1 j.1 (hlen.symm ▸ i.2) (hlen.symm ▸ j.2) hij
    have hne : (q i).1 ≠ (q j).1 := hq0_x (v0 i) (v0 j) (v0.injective.ne hij.ne)
    exact lt_of_le_of_ne hle hne
  · intro a b c hab hac hbc
    rw [hq0_orient]
    exact orient_ne_zero (hp.1.ne (v0.injective.ne hab))
      (hp.2 (v0 a) (v0 b) (v0 c) (v0.injective.ne hab) (v0.injective.ne hac) (v0.injective.ne hbc))
  · intro m
    have hlc : ∀ u v : Fin n, leftCount q u v = leftCount p (v0 u) (v0 v) := by
      intro u v
      simp only [leftCount]
      refine Finset.card_bij (fun w _ => v0 w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        simpa only [q, hq0_orient] using hw
      · intro w₁ _ w₂ _ h; exact v0.injective h
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨v0.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, v0.apply_symm_apply w⟩
        simpa only [q, hq0_orient, v0.apply_symm_apply] using hw
    simp only [directedLE]
    refine Finset.card_bij (fun uv _ => (v0 uv.1, v0 uv.2)) ?_ ?_ ?_
    · intro uv huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      exact ⟨v0.injective.ne huv.1, by rw [← hlc]; exact huv.2⟩
    · intro uv₁ _ uv₂ _ h
      exact Prod.ext (v0.injective (congrArg Prod.fst h)) (v0.injective (congrArg Prod.snd h))
    · intro uv huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
      refine ⟨(v0.symm uv.1, v0.symm uv.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Prod.ext (v0.apply_symm_apply uv.1) (v0.apply_symm_apply uv.2)⟩
      exact ⟨v0.symm.injective.ne huv.1, by rw [hlc, v0.apply_symm_apply, v0.apply_symm_apply]; exact huv.2⟩

private noncomputable def slopeOf {n : ℕ} (q : Fin n → Plane) (i j : Fin n) : ℝ :=
  ((q j).2 - (q i).2) / ((q j).1 - (q i).1)

private noncomputable def projG {n : ℕ} (q : Fin n → Plane) (s : ℝ) (w : Fin n) : ℝ :=
  (q w).2 - s * (q w).1

private lemma projG_sub {n : ℕ} (q : Fin n → Plane) (hx : ∀ i j : Fin n, i < j → (q i).1 < (q j).1)
    {i j : Fin n} (hij : i < j) (s : ℝ) :
    projG q s j - projG q s i = ((q j).1 - (q i).1) * (slopeOf q i j - s) := by
  have hne : (q j).1 - (q i).1 ≠ 0 := sub_ne_zero.mpr (hx i j hij).ne'
  simp only [projG, slopeOf]
  field_simp
  ring

private lemma projG_orient {n : ℕ} (q : Fin n → Plane) (hx : ∀ i j : Fin n, i < j → (q i).1 < (q j).1)
    {i j : Fin n} (hij : i < j) (w : Fin n) :
    projG q (slopeOf q i j) w - projG q (slopeOf q i j) i =
      orient (q i) (q j) (q w) / ((q j).1 - (q i).1) := by
  have hne : (q j).1 - (q i).1 ≠ 0 := sub_ne_zero.mpr (hx i j hij).ne'
  simp only [projG, slopeOf, orient]
  field_simp
  ring

private noncomputable def lePair {n : ℕ} (q : Fin n → Plane) (a b : Fin n × Fin n) : Prop :=
  slopeOf q a.1 a.2 < slopeOf q b.1 b.2 ∨
    (slopeOf q a.1 a.2 = slopeOf q b.1 b.2 ∧ (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))

private lemma lePair_refl {n : ℕ} (q : Fin n → Plane) (a : Fin n × Fin n) : lePair q a a :=
  Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩

private lemma lePair_trans {n : ℕ} (q : Fin n → Plane) {a b c : Fin n × Fin n}
    (hab : lePair q a b) (hbc : lePair q b c) : lePair q a c := by
  rcases hab with h1 | ⟨e1, h1⟩ <;> rcases hbc with h2 | ⟨e2, h2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · refine Or.inr ⟨e1.trans e2, ?_⟩
    rcases h1 with h1 | ⟨ea1, h1⟩ <;> rcases h2 with h2 | ⟨ea2, h2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (ea2 ▸ h1)
    · exact Or.inl (ea1.symm ▸ h2)
    · exact Or.inr ⟨ea1.trans ea2, h1.trans h2⟩

private lemma lePair_antisymm {n : ℕ} (q : Fin n → Plane) {a b : Fin n × Fin n}
    (hab : lePair q a b) (hba : lePair q b a) : a = b := by
  rcases hab with h1 | ⟨e1, h1⟩ <;> rcases hba with h2 | ⟨e2, h2⟩
  · exact absurd (h1.trans h2) (lt_irrefl _)
  · exact absurd h1 (e2 ▸ lt_irrefl _)
  · exact absurd h2 (e1 ▸ lt_irrefl _)
  · rcases h1 with h1 | ⟨ea1, h1⟩ <;> rcases h2 with h2 | ⟨ea2, h2⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd h1 (ea2 ▸ lt_irrefl _)
    · exact absurd h2 (ea1 ▸ lt_irrefl _)
    · exact Prod.ext ea1 (le_antisymm h1 h2)

private lemma lePair_total {n : ℕ} (q : Fin n → Plane) (a b : Fin n × Fin n) :
    lePair q a b ∨ lePair q b a := by
  rcases lt_trichotomy (slopeOf q a.1 a.2) (slopeOf q b.1 b.2) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
    · exact Or.inl (Or.inr ⟨h, Or.inl h1⟩)
    · rcases le_total a.2 b.2 with h2 | h2
      · exact Or.inl (Or.inr ⟨h, Or.inr ⟨h1, h2⟩⟩)
      · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨h1.symm, h2⟩⟩)
    · exact Or.inr (Or.inr ⟨h.symm, Or.inl h1⟩)
  · exact Or.inr (Or.inl h)

private lemma pairs_card_eq {n : ℕ} :
    (Finset.univ.filter fun uv : Fin n × Fin n => uv.1 < uv.2).card = n * (n - 1) / 2 := by
  have h_bij : (Finset.univ.filter fun uv : Fin n × Fin n => uv.1 < uv.2).card =
      ∑ j : Fin n, j.1 := by
    have hsigma : (Finset.univ.filter fun uv : Fin n × Fin n => uv.1 < uv.2).card =
        ((Finset.univ : Finset (Fin n)).sigma fun j => Finset.univ.filter fun i : Fin n => i < j).card := by
      refine Finset.card_bij (fun uv _ => ⟨uv.2, uv.1⟩) ?_ ?_ ?_
      · intro uv huv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at huv ⊢; exact huv
      · intro uv₁ _ uv₂ _ h; exact Prod.ext (congrArg Sigma.snd h) (congrArg Sigma.fst h)
      · rintro ⟨j, i⟩ hji
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hji
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, rfl⟩
    rw [hsigma, Finset.card_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_ |>.trans (Finset.card_range j.1)
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro x hx; exact ⟨⟨x, by have := Finset.mem_range.mp hx; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩
  rw [h_bij]
  clear h_bij
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
    rw [ih]
    have hmul : m * (m - 1) + 2 * m = (m + 1) * m := by
      cases m with
      | zero => simp
      | succ k => simp; ring
    rw [← Nat.add_mul_div_left _ _ (by decide : 0 < 2), hmul]

private lemma perm_symm_card_lt {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n) :
    (Finset.univ.filter fun w : Fin n => π.symm w < π.symm u).card = (π.symm u).1 := by
  refine Finset.card_bij (fun w _ => (π.symm w).1) ?_ ?_ ?_ |>.trans (Finset.card_range (π.symm u).1)
  · intro w hw; exact Finset.mem_range.mpr (Finset.mem_filter.mp hw).2
  · intro w₁ _ w₂ _ h; exact π.symm.injective (Fin.ext h)
  · intro x hx
    have hx' := Finset.mem_range.mp hx
    refine ⟨π ⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simp only [Equiv.symm_apply_apply]; exact hx'
    · simp only [Equiv.symm_apply_apply]

private lemma revPerm_of_order {n : ℕ} (π : Equiv.Perm (Fin n))
    (hord : ∀ u v : Fin n, π.symm u < π.symm v ↔ v < u) :
    π = revPerm n := by
  ext i
  have h1 : (π.symm (π i)).1 = (Finset.univ.filter fun w : Fin n => π.symm w < π.symm (π i)).card :=
    (perm_symm_card_lt π (π i)).symm
  have h2 : (Finset.univ.filter fun w : Fin n => π.symm w < π.symm (π i)) =
      Finset.univ.filter fun w : Fin n => π i < w := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hord w (π i)
  rw [h2, Equiv.symm_apply_apply] at h1
  have h3 : (Finset.univ.filter fun w : Fin n => π i < w).card = n - 1 - (π i).1 := by
    refine Finset.card_bij (fun w _ => w.1 - ((π i).1 + 1)) ?_ ?_ ?_ |>.trans (Finset.card_range (n - 1 - (π i).1))
    · intro w hw; have := (Finset.mem_filter.mp hw).2; exact Finset.mem_range.mpr (by omega)
    · intro w₁ hw₁ w₂ hw₂ h
      have h1' := (Finset.mem_filter.mp hw₁).2
      have h2' := (Finset.mem_filter.mp hw₂).2
      exact Fin.ext (by omega)
    · intro x hx; have hx' := Finset.mem_range.mp hx
      exact ⟨⟨(π i).1 + 1 + x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega)⟩, by dsimp; omega⟩
  rw [h3] at h1
  have hrev : (revPerm n i).1 = n - 1 - i.1 := by dsimp [revPerm]; omega
  rw [hrev]
  omega

theorem slope_sweep_critical_bound {n : ℕ} (hn : 2 ≤ n) (p : Fin n → Plane) (hp : GeneralPosition p)
    (k : ℕ) (hk0 : 0 < k) (hk : 2 * k < n) :
    3 * (k * (k + 1) / 2) ≤ directedLE p (k - 1) := by
  classical
  obtain ⟨q, hx, hgp, hdir⟩ := exists_x_ordered p hp
  rw [← hdir (k - 1)]
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun uv => uv.1 < uv.2
  have : Std.Total (lePair q) := ⟨lePair_total q⟩
  have : IsTrans (Fin n × Fin n) (lePair q) := ⟨fun _ _ _ => lePair_trans q⟩
  have : Std.Antisymm (lePair q) := ⟨fun _ _ => lePair_antisymm q⟩
  let pairs : List (Fin n × Fin n) := P.sort (lePair q)
  have hpairs_nd : pairs.Nodup := Finset.sort_nodup _ _
  have hpairs_sorted : pairs.Pairwise (lePair q) := Finset.pairwise_sort _ _
  have hpairs_mem : ∀ uv : Fin n × Fin n, uv ∈ pairs ↔ uv.1 < uv.2 := fun uv => by
    simp only [pairs, Finset.mem_sort, P, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpairs_len : pairs.length = n * (n - 1) / 2 := by
    rw [Finset.length_sort]
    exact pairs_card_eq
  let ltAt (t : ℕ) (u v : Fin n) : Prop :=
    (u < v ∧ (u, v) ∉ pairs.take t) ∨ (v < u ∧ (v, u) ∈ pairs.take t)
  have hltAt_irrefl : ∀ t u, ¬ ltAt t u u := by
    intro t u h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl u h
  have hltAt_trich : ∀ t u v, u ≠ v → ltAt t u v ∨ ltAt t v u := by
    intro t u v huv
    rcases lt_or_gt_of_ne huv with h | h
    · by_cases hm : (u, v) ∈ pairs.take t
      · exact Or.inr (Or.inr ⟨h, hm⟩)
      · exact Or.inl (Or.inl ⟨h, hm⟩)
    · by_cases hm : (v, u) ∈ pairs.take t
      · exact Or.inl (Or.inr ⟨h, hm⟩)
      · exact Or.inr (Or.inl ⟨h, hm⟩)
  have hltAt_asymm : ∀ t u v, ltAt t u v → ¬ ltAt t v u := by
    intro t u v h1 h2
    rcases h1 with ⟨h1, hm1⟩ | ⟨h1, hm1⟩ <;> rcases h2 with ⟨h2, hm2⟩ | ⟨h2, hm2⟩
    · exact absurd (h1.trans h2) (lt_irrefl u)
    · exact hm1 hm2
    · exact hm2 hm1
    · exact absurd (h1.trans h2) (lt_irrefl v)
  have hltAt_trans : ∀ t (ht : t ≤ pairs.length) u v w,
      ltAt t u v → ltAt t v w → ltAt t u w := by
    intro t ht u v w huv hvw
    have hne_uv : u ≠ v := by rintro rfl; exact hltAt_irrefl t u huv
    have hne_vw : v ≠ w := by rintro rfl; exact hltAt_irrefl t v hvw
    have hne_uw : u ≠ w := by
      rintro rfl
      exact hltAt_asymm t u v huv hvw
    by_cases ht_len : t < pairs.length
    · let s0 := slopeOf q (pairs[t]).1 (pairs[t]).2
      have h_le_s0 : ∀ x y : Fin n, ltAt t x y → projG q s0 x ≤ projG q s0 y := by
        intro x y hxy
        rcases hxy with ⟨hxy_lt, hnot⟩ | ⟨hyx_lt, hin⟩
        · have hmem_xy : (x, y) ∈ pairs := (hpairs_mem (x, y)).mpr hxy_lt
          obtain ⟨idx, hidx_len, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_xy
          have h_ge_t : t ≤ idx := by
            by_contra hlt_t
            exact hnot (List.mem_iff_getElem.mpr ⟨idx, by simp [List.length_take]; omega,
              by rw [List.getElem_take, hidx_eq]⟩)
          have hle_p : lePair q pairs[t] pairs[idx] := by
            rcases eq_or_lt_of_le h_ge_t with heq | hgt
            · subst heq; exact lePair_refl q _
            · exact (List.pairwise_iff_getElem.mp hpairs_sorted) t idx ht_len hidx_len hgt
          rw [hidx_eq] at hle_p
          have hs_le : s0 ≤ slopeOf q x y := by
            rcases hle_p with hs | ⟨hs, _⟩
            · exact hs.le
            · exact hs.le
          have hsub := projG_sub q hx hxy_lt s0
          have hx_pos : 0 < (q y).1 - (q x).1 := sub_pos.mpr (hx x y hxy_lt)
          nlinarith
        · obtain ⟨idx, hidx_len, hidx_eq⟩ := List.mem_iff_getElem.mp hin
          have hlt_t : idx < t := lt_of_lt_of_le hidx_len (by rw [List.length_take]; exact min_le_left _ _)
          rw [List.getElem_take] at hidx_eq
          have hle_p : lePair q pairs[idx] pairs[t] :=
            (List.pairwise_iff_getElem.mp hpairs_sorted) idx t (by omega) ht_len hlt_t
          rw [hidx_eq] at hle_p
          have hs_le : slopeOf q y x ≤ s0 := by
            rcases hle_p with hs | ⟨hs, _⟩
            · exact hs.le
            · exact hs.le
          have hsub := projG_sub q hx hyx_lt s0
          have hx_pos : 0 < (q x).1 - (q y).1 := sub_pos.mpr (hx y x hyx_lt)
          nlinarith
      have hg_uv := h_le_s0 u v huv
      have hg_vw := h_le_s0 v w hvw
      have h_lt_uw : projG q s0 u < projG q s0 w := by
        rcases eq_or_lt_of_le (hg_uv.trans hg_vw) with heq | hlt
        · exfalso
          have heq1 : projG q s0 u = projG q s0 v := le_antisymm hg_uv (heq ▸ hg_vw)
          have heq2 : projG q s0 v = projG q s0 w := le_antisymm hg_vw (heq.symm ▸ hg_uv)
          have hor : orient (q u) (q v) (q w) = 0 := by
            simp only [projG] at heq1 heq2
            simp only [orient]
            have h1 : (q v).2 - (q u).2 = s0 * ((q v).1 - (q u).1) := by linarith
            have h2 : (q w).2 - (q u).2 = s0 * ((q w).1 - (q u).1) := by linarith
            rw [h1, h2]; ring
          exact hgp u v w hne_uv hne_uw hne_vw hor
        · exact hlt
      rcases hltAt_trich t u w hne_uw with huw | hwu
      · exact huw
      · exact absurd (h_lt_uw.trans_le (h_le_s0 w u hwu)) (lt_irrefl _)
    · have ht_eq : t = pairs.length := by omega
      subst ht_eq
      have h_iff : ∀ x y : Fin n, ltAt pairs.length x y ↔ y < x := by
        intro x y
        simp only [ltAt, List.take_length]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
          · exact absurd ((hpairs_mem (x, y)).mpr h1) h2
          · exact h1
        · intro h1
          exact Or.inr ⟨h1, (hpairs_mem (y, x)).mpr h1⟩
      rw [h_iff] at huv hvw ⊢
      exact hvw.trans huv
  let posAtSlope (t : ℕ) : ℕ :=
    if h : t < pairs.length then
      (Finset.univ.filter fun w : Fin n => ltAt t w (pairs[t]).1).card
    else 0
  have hpos_spec : ∀ t (ht : t < pairs.length),
      let i := (pairs[t]).1
      let j := (pairs[t]).2
      posAtSlope t = leftCount q j i ∧ posAtSlope t + 1 < n := by
    intro t ht i j
    have hij : i < j := (hpairs_mem pairs[t]).mp (List.getElem_mem _)
    have hnot_take : (i, j) ∉ pairs.take t := by
      intro hmem
      obtain ⟨idx, hidx_len, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
      rw [List.length_take] at hidx_len
      rw [List.getElem_take] at hidx_eq
      have hidx_t : idx < t := by omega
      have heq_p : pairs[idx] = pairs[t] := hidx_eq.trans (Prod.ext rfl rfl)
      have := (List.nodup_iff_injective_getElem.mp hpairs_nd) (a₁ := ⟨idx, by omega⟩) (a₂ := ⟨t, ht⟩) heq_p
      have hval := congrArg Fin.val this
      dsimp only at hval
      omega
    have h_filt_eq : (Finset.univ.filter fun w : Fin n => ltAt t w i) =
        (Finset.univ.filter fun w : Fin n => 0 < orient (q j) (q i) (q w)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hwi : w = i
      · subst hwi
        exact ⟨fun h => absurd h (hltAt_irrefl t i), fun h => by rw [orient_self_right] at h; exact absurd h (lt_irrefl 0)⟩
      · by_cases hwj : w = j
        · subst hwj
          rw [orient_self_left]
          refine ⟨fun hlt => ?_, fun h => absurd h (lt_irrefl 0)⟩
          rcases hlt with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact absurd (hij.trans h1) (lt_irrefl _)
          · exact absurd h2 hnot_take
        · have hor_ne : orient (q i) (q j) (q w) ≠ 0 := hgp i j w hij.ne (Ne.symm hwi) (Ne.symm hwj)
          have hx_pos : 0 < (q j).1 - (q i).1 := sub_pos.mpr (hx i j hij)
          have hg_eq := projG_orient q hx hij w
          have hg_ne : projG q (slopeOf q i j) w ≠ projG q (slopeOf q i j) i := by
            intro heq
            rw [heq, sub_self, eq_comm, div_eq_zero_iff] at hg_eq
            rcases hg_eq with h0 | h0
            · exact hor_ne h0
            · linarith
          constructor
          · intro hlt
            have hle : projG q (slopeOf q i j) w ≤ projG q (slopeOf q i j) i := by
              rcases hlt with ⟨hw_lt, hnot⟩ | ⟨hi_lt, hin⟩
              · have hmem_wi : (w, i) ∈ pairs := (hpairs_mem (w, i)).mpr hw_lt
                obtain ⟨idx, hidx_len, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_wi
                have h_ge_t : t ≤ idx := by
                  by_contra hlt_t
                  exact hnot (List.mem_iff_getElem.mpr ⟨idx, by simp [List.length_take]; omega,
                    by rw [List.getElem_take, hidx_eq]⟩)
                have hle_p : lePair q pairs[t] pairs[idx] := by
                  rcases eq_or_lt_of_le h_ge_t with heq | hgt
                  · subst heq; exact lePair_refl q _
                  · exact (List.pairwise_iff_getElem.mp hpairs_sorted) t idx ht hidx_len hgt
                rw [hidx_eq] at hle_p
                have hs_le : slopeOf q i j ≤ slopeOf q w i := by
                  rcases hle_p with hs | ⟨hs, _⟩ <;> exact hs.le
                have hsub := projG_sub q hx hw_lt (slopeOf q i j)
                have hx_pos' : 0 < (q i).1 - (q w).1 := sub_pos.mpr (hx w i hw_lt)
                nlinarith
              · obtain ⟨idx, hidx_len, hidx_eq⟩ := List.mem_iff_getElem.mp hin
                have hlt_t : idx < t := lt_of_lt_of_le hidx_len (by rw [List.length_take]; exact min_le_left _ _)
                rw [List.getElem_take] at hidx_eq
                have hle_p : lePair q pairs[idx] pairs[t] :=
                  (List.pairwise_iff_getElem.mp hpairs_sorted) idx t (by omega) ht hlt_t
                rw [hidx_eq] at hle_p
                have hs_le : slopeOf q i w ≤ slopeOf q i j := by
                  rcases hle_p with hs | ⟨hs, _⟩ <;> exact hs.le
                have hsub := projG_sub q hx hi_lt (slopeOf q i j)
                have hx_pos' : 0 < (q w).1 - (q i).1 := sub_pos.mpr (hx i w hi_lt)
                nlinarith
            have hlt_g : projG q (slopeOf q i j) w < projG q (slopeOf q i j) i :=
              lt_of_le_of_ne hle hg_ne
            have hneg : orient (q i) (q j) (q w) < 0 := by
              have : (projG q (slopeOf q i j) w - projG q (slopeOf q i j) i) * ((q j).1 - (q i).1) =
                  orient (q i) (q j) (q w) := by
                rw [hg_eq, div_mul_cancel₀ _ hx_pos.ne']
              nlinarith
            rw [orient_swap_ab]; linarith
          · intro hor_pos
            rw [orient_swap_ab] at hor_pos
            have hlt_g : projG q (slopeOf q i j) w < projG q (slopeOf q i j) i := by
              have : projG q (slopeOf q i j) w - projG q (slopeOf q i j) i < 0 := by
                rw [hg_eq]; exact div_neg_of_neg_of_pos (by linarith) hx_pos
              linarith
            rcases hltAt_trich t w i hwi with hlt | hgt
            · exact hlt
            · exfalso
              have hle_g : projG q (slopeOf q i j) i ≤ projG q (slopeOf q i j) w := by
                rcases hgt with ⟨hi_lt, hnot⟩ | ⟨hw_lt, hin⟩
                · have hmem_iw : (i, w) ∈ pairs := (hpairs_mem (i, w)).mpr hi_lt
                  obtain ⟨idx, hidx_len, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_iw
                  have h_ge_t : t ≤ idx := by
                    by_contra hlt_t
                    exact hnot (List.mem_iff_getElem.mpr ⟨idx, by simp [List.length_take]; omega,
                      by rw [List.getElem_take, hidx_eq]⟩)
                  have hle_p : lePair q pairs[t] pairs[idx] := by
                    rcases eq_or_lt_of_le h_ge_t with heq | hgt'
                    · subst heq; exact lePair_refl q _
                    · exact (List.pairwise_iff_getElem.mp hpairs_sorted) t idx ht hidx_len hgt'
                  rw [hidx_eq] at hle_p
                  have hs_le : slopeOf q i j ≤ slopeOf q i w := by
                    rcases hle_p with hs | ⟨hs, _⟩ <;> exact hs.le
                  have hsub := projG_sub q hx hi_lt (slopeOf q i j)
                  have hx_pos' : 0 < (q w).1 - (q i).1 := sub_pos.mpr (hx i w hi_lt)
                  nlinarith
                · obtain ⟨idx, hidx_len, hidx_eq⟩ := List.mem_iff_getElem.mp hin
                  rw [List.length_take] at hidx_len
                  have hlt_t : idx < t := by omega
                  rw [List.getElem_take] at hidx_eq
                  have hle_p : lePair q pairs[idx] pairs[t] :=
                    (List.pairwise_iff_getElem.mp hpairs_sorted) idx t (by omega) ht hlt_t
                  rw [hidx_eq] at hle_p
                  have hs_le : slopeOf q w i ≤ slopeOf q i j := by
                    rcases hle_p with hs | ⟨hs, _⟩ <;> exact hs.le
                  have hsub := projG_sub q hx hw_lt (slopeOf q i j)
                  have hx_pos' : 0 < (q i).1 - (q w).1 := sub_pos.mpr (hx w i hw_lt)
                  nlinarith
              linarith
    have hpos_eq : posAtSlope t = leftCount q j i := by
      simp only [posAtSlope, ht, dite_true, leftCount]
      exact congrArg Finset.card h_filt_eq
    have hsum := leftCount_swap q hgp hij.ne'
    exact ⟨hpos_eq, by omega⟩
  let ts : List ℕ := (List.range pairs.length).map posAtSlope
  have hts_len : ts.length = n * (n - 1) / 2 := by
    simp only [ts, List.length_map, List.length_range, hpairs_len]
  have hts_get : ∀ t (ht : t < pairs.length), ts[t]'(by simp [ts, ht]) = posAtSlope t := by
    intro t ht; simp [ts]
  have hperm_ord : ∀ t (ht : t ≤ pairs.length) (u v : Fin n),
      (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t)).symm u <
      (applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t)).symm v ↔ ltAt t u v := by
    intro t
    induction t with
    | zero =>
      intro _ u v
      simp only [List.take_zero, applySwaps, ltAt,
        List.not_mem_nil, not_false_eq_true, and_true, and_false, or_false]
      rfl
    | succ t ih =>
      intro ht u v
      have ht_lt : t < pairs.length := by omega
      have ih' := ih ht_lt.le
      have htake : ts.take (t + 1) = ts.take t ++ [ts[t]'(by simp [ts, ht_lt])] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [ts, ht_lt]), Option.toList_some]
      rw [htake, applySwaps_append]
      let π := applySwaps (1 : Equiv.Perm (Fin n)) (ts.take t)
      change (applySwaps π [ts[t]'(by simp [ts, ht_lt])]).symm u <
          (applySwaps π [ts[t]'(by simp [ts, ht_lt])]).symm v ↔ ltAt (t + 1) u v
      simp only [applySwaps]
      have hpos := hpos_spec t ht_lt
      have hr_eq : ts[t]'(by simp [ts, ht_lt]) = posAtSlope t := hts_get t ht_lt
      let r := posAtSlope t
      have hr_lt : r + 1 < n := hpos.2
      have hsw : swapAt n r = Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr_lt⟩ := by
        simp only [swapAt, hr_lt, dite_true]
      rw [hr_eq, hsw]
      let i := (pairs[t]).1
      let j := (pairs[t]).2
      have hij : i < j := (hpairs_mem pairs[t]).mp (List.getElem_mem _)
      have hnot_take : (i, j) ∉ pairs.take t := by
        intro hmem
        obtain ⟨idx, hidx_len, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
        rw [List.length_take] at hidx_len
        rw [List.getElem_take] at hidx_eq
        have heq_p : pairs[idx] = pairs[t] := hidx_eq.trans (Prod.ext rfl rfl)
        have := (List.nodup_iff_injective_getElem.mp hpairs_nd) (a₁ := ⟨idx, by omega⟩) (a₂ := ⟨t, ht_lt⟩) heq_p
        have hval := congrArg Fin.val this
        dsimp only at hval
        omega
      have hπ_i : (π.symm i).1 = r := by
        rw [← perm_symm_card_lt π i]
        have hfeq : (Finset.univ.filter fun w : Fin n => π.symm w < π.symm i) =
            Finset.univ.filter fun w : Fin n => ltAt t w i := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ih' w i
        rw [hfeq]
        simp only [r, posAtSlope, ht_lt, dite_true]; rfl
      have hπ_j : (π.symm j).1 = r + 1 := by
        rw [← perm_symm_card_lt π j]
        have ih_pi : ∀ x y : Fin n, π.symm x < π.symm y ↔ ltAt t x y := ih'
        have hfeq : (Finset.univ.filter fun w : Fin n => π.symm w < π.symm j) =
            insert i (Finset.univ.filter fun w : Fin n => ltAt t w i) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ih_pi]
          have hg_ij : projG q (slopeOf q i j) j = projG q (slopeOf q i j) i := by
            have := projG_sub q hx hij (slopeOf q i j)
            linarith
          have h_no_between : ∀ x : Fin n, x ≠ i → x ≠ j → ¬ (ltAt t i x ∧ ltAt t x j) := by
            intro x hxi hxj ⟨hix, hxj_lt⟩
            have hor_ne : orient (q i) (q j) (q x) ≠ 0 := hgp i j x hij.ne hxi.symm hxj.symm
            have hx_pos : 0 < (q j).1 - (q i).1 := sub_pos.mpr (hx i j hij)
            have hg_eq := projG_orient q hx hij x
            have hg_ne : projG q (slopeOf q i j) x ≠ projG q (slopeOf q i j) i := by
              intro heq
              rw [heq, sub_self, eq_comm, div_eq_zero_iff] at hg_eq
              rcases hg_eq with h0 | h0
              · exact hor_ne h0
              · linarith
            have hle1 : projG q (slopeOf q i j) i ≤ projG q (slopeOf q i j) x := by
              rcases hix with ⟨h1, hnot⟩ | ⟨h1, hin⟩
              · have hmem_ix : (i, x) ∈ pairs := (hpairs_mem (i, x)).mpr h1
                obtain ⟨idx, hidx_len, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_ix
                have h_ge_t : t ≤ idx := by
                  by_contra hlt_t
                  exact hnot (List.mem_iff_getElem.mpr ⟨idx, by simp [List.length_take]; omega,
                    by rw [List.getElem_take, hidx_eq]⟩)
                have hle_p : lePair q pairs[t] pairs[idx] := by
                  rcases eq_or_lt_of_le h_ge_t with heq | hgt'
                  · subst heq; exact lePair_refl q _
                  · exact (List.pairwise_iff_getElem.mp hpairs_sorted) t idx ht_lt hidx_len hgt'
                rw [hidx_eq] at hle_p
                have hs_le : slopeOf q i j ≤ slopeOf q i x := by
                  rcases hle_p with hs | ⟨hs, _⟩ <;> exact hs.le
                have hsub := projG_sub q hx h1 (slopeOf q i j)
                have hx_pos' : 0 < (q x).1 - (q i).1 := sub_pos.mpr (hx i x h1)
                nlinarith
              · obtain ⟨idx, hidx_len, hidx_eq⟩ := List.mem_iff_getElem.mp hin
                have hlt_t : idx < t := lt_of_lt_of_le hidx_len (by rw [List.length_take]; exact min_le_left _ _)
                rw [List.getElem_take] at hidx_eq
                have hle_p : lePair q pairs[idx] pairs[t] :=
                  (List.pairwise_iff_getElem.mp hpairs_sorted) idx t (by omega) ht_lt hlt_t
                rw [hidx_eq] at hle_p
                have hs_le : slopeOf q x i ≤ slopeOf q i j := by
                  rcases hle_p with hs | ⟨hs, _⟩ <;> exact hs.le
                have hsub := projG_sub q hx h1 (slopeOf q i j)
                have hx_pos' : 0 < (q i).1 - (q x).1 := sub_pos.mpr (hx x i h1)
                nlinarith
            have hle2 : projG q (slopeOf q i j) x ≤ projG q (slopeOf q i j) j := by
              rcases hxj_lt with ⟨h1, hnot⟩ | ⟨h1, hin⟩
              · have hmem_xj : (x, j) ∈ pairs := (hpairs_mem (x, j)).mpr h1
                obtain ⟨idx, hidx_len, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_xj
                have h_ge_t : t ≤ idx := by
                  by_contra hlt_t
                  exact hnot (List.mem_iff_getElem.mpr ⟨idx, by simp [List.length_take]; omega,
                    by rw [List.getElem_take, hidx_eq]⟩)
                have hle_p : lePair q pairs[t] pairs[idx] := by
                  rcases eq_or_lt_of_le h_ge_t with heq | hgt'
                  · subst heq; exact lePair_refl q _
                  · exact (List.pairwise_iff_getElem.mp hpairs_sorted) t idx ht_lt hidx_len hgt'
                rw [hidx_eq] at hle_p
                have hs_le : slopeOf q i j ≤ slopeOf q x j := by
                  rcases hle_p with hs | ⟨hs, _⟩ <;> exact hs.le
                have hsub := projG_sub q hx h1 (slopeOf q i j)
                have hx_pos' : 0 < (q j).1 - (q x).1 := sub_pos.mpr (hx x j h1)
                nlinarith
              · obtain ⟨idx, hidx_len, hidx_eq⟩ := List.mem_iff_getElem.mp hin
                have hlt_t : idx < t := lt_of_lt_of_le hidx_len (by rw [List.length_take]; exact min_le_left _ _)
                rw [List.getElem_take] at hidx_eq
                have hle_p : lePair q pairs[idx] pairs[t] :=
                  (List.pairwise_iff_getElem.mp hpairs_sorted) idx t (by omega) ht_lt hlt_t
                rw [hidx_eq] at hle_p
                have hs_le : slopeOf q j x ≤ slopeOf q i j := by
                  rcases hle_p with hs | ⟨hs, _⟩ <;> exact hs.le
                have hsub := projG_sub q hx h1 (slopeOf q i j)
                have hx_pos' : 0 < (q x).1 - (q j).1 := sub_pos.mpr (hx j x h1)
                nlinarith
            have heq_gx : projG q (slopeOf q i j) x = projG q (slopeOf q i j) i := by linarith
            exact hg_ne heq_gx
          constructor
          · intro hwj
            by_cases hwi : w = i
            · exact Or.inl hwi
            · right
              have hwj_ne : w ≠ j := by rintro rfl; exact hltAt_irrefl t j hwj
              rcases hltAt_trich t w i hwi with h | h
              · exact h
              · exact absurd ⟨h, hwj⟩ (h_no_between w hwi hwj_ne)
          · rintro (rfl | hwi)
            · exact Or.inl ⟨hij, hnot_take⟩
            · exact hltAt_trans t ht_lt.le w i j hwi (Or.inl ⟨hij, hnot_take⟩)
        rw [hfeq, Finset.card_insert_of_notMem]
        · have : (Finset.univ.filter fun w : Fin n => ltAt t w i).card = r := by
            simp only [r, posAtSlope, ht_lt, dite_true]; rfl
          rw [this]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hltAt_irrefl t i
      have htake_pairs : pairs.take (t + 1) = pairs.take t ++ [(i, j)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem ht_lt, Option.toList_some]
      have h_lt_succ : ∀ x y : Fin n,
          ltAt (t + 1) x y ↔
            if (x = i ∧ y = j) then False
            else if (x = j ∧ y = i) then True
            else ltAt t x y := by
        intro x y
        simp only [ltAt, htake_pairs, List.mem_append, List.mem_singleton, not_or]
        split_ifs with h1 h2
        · rcases h1 with ⟨rfl, rfl⟩
          simp only [iff_false]
          rintro (⟨_, _, hne⟩ | ⟨h_lt, _⟩)
          · exact absurd trivial hne
          · exact absurd (hij.trans h_lt) (lt_irrefl _)
        · rcases h2 with ⟨rfl, rfl⟩
          simp only [iff_true]
          exact Or.inr ⟨hij, Or.inr trivial⟩
        · constructor
          · rintro (⟨hxy, hn1, hn2⟩ | ⟨hyx, hin | heq⟩)
            · exact Or.inl ⟨hxy, hn1⟩
            · exact Or.inr ⟨hyx, hin⟩
            · exfalso; exact h2 ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩
          · rintro (⟨hxy, hn1⟩ | ⟨hyx, hin⟩)
            · refine Or.inl ⟨hxy, hn1, fun heq => h1 ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩⟩
            · exact Or.inr ⟨hyx, Or.inl hin⟩
      rw [h_lt_succ]
      let aFin : Fin n := ⟨r, by omega⟩
      let bFin : Fin n := ⟨r + 1, hr_lt⟩
      have hsw_symm : ∀ x : Fin n,
          ((π * Equiv.swap aFin bFin).symm x).1 =
            if x = i then r + 1 else if x = j then r else (π.symm x).1 := by
        intro x
        change ((Equiv.swap aFin bFin * π.symm) x).1 = _
        rw [Equiv.Perm.coe_mul, Function.comp_apply]
        have h_pi_a : π.symm i = aFin := Fin.ext hπ_i
        have h_pi_b : π.symm j = bFin := Fin.ext hπ_j
        by_cases hxi : x = i
        · subst hxi; rw [h_pi_a, Equiv.swap_apply_left]; simp [bFin]
        · by_cases hxj : x = j
          · subst hxj; rw [h_pi_b, Equiv.swap_apply_right]; simp [aFin, hij.ne']
          · have hne1 : π.symm x ≠ aFin := fun h => hxi (π.symm.injective (h.trans h_pi_a.symm))
            have hne2 : π.symm x ≠ bFin := fun h => hxj (π.symm.injective (h.trans h_pi_b.symm))
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            simp [hxi, hxj]
      change ((π * Equiv.swap aFin bFin).symm u).1 < ((π * Equiv.swap aFin bFin).symm v).1 ↔ _
      rw [hsw_symm u, hsw_symm v]
      have huv_ord : (π.symm u).1 < (π.symm v).1 ↔ ltAt t u v := ih' u v
      have hui_ord : (π.symm u).1 < (π.symm i).1 ↔ ltAt t u i := ih' u i
      have hiv_ord : (π.symm i).1 < (π.symm v).1 ↔ ltAt t i v := ih' i v
      have huj_ord : (π.symm u).1 < (π.symm j).1 ↔ ltAt t u j := ih' u j
      have hjv_ord : (π.symm j).1 < (π.symm v).1 ↔ ltAt t j v := ih' j v
      by_cases hui : u = i <;> by_cases hvj : v = j <;> by_cases huj : u = j <;> by_cases hvi : v = i
      all_goals try (exfalso; exact hij.ne (hui.symm.trans huj))
      all_goals try (exfalso; exact hij.ne (hvi.symm.trans hvj))
      all_goals simp only [hui, hvj, huj, hvi, ↓reduceIte, and_true, and_false, hij.ne, hij.ne']
      · -- u = i, v = j
        simp
      · -- u = i, v ≠ j, v = i
        subst hui hvi; simpa using hltAt_irrefl t i
      · -- u = i, v ≠ i, v ≠ j
        rw [← hiv_ord, hπ_i]
        have h_pi_v_ne : (π.symm v).1 ≠ r + 1 := fun h => hvj (π.symm.injective (Fin.ext (h.trans hπ_j.symm)))
        constructor <;> intro <;> omega
      · -- u = j, v = j
        subst huj hvj; simpa using hltAt_irrefl t j
      · -- u ≠ i, u ≠ j, v = j
        rw [← huj_ord, hπ_j]
        have h_pi_u_ne : (π.symm u).1 ≠ r := fun h => hui (π.symm.injective (Fin.ext (h.trans hπ_i.symm)))
        constructor <;> intro <;> omega
      · -- u = j, v = i
        simp
      · -- u = j, v ≠ i, v ≠ j
        rw [← hjv_ord, hπ_j]
        have h_pi_v_ne : (π.symm v).1 ≠ r + 1 := fun h => hvj (π.symm.injective (Fin.ext (h.trans hπ_j.symm)))
        constructor <;> intro <;> omega
      · -- u ≠ i, u ≠ j, v = i
        rw [← hui_ord, hπ_i]
        have h_pi_u_ne : (π.symm u).1 ≠ r := fun h => hui (π.symm.injective (Fin.ext (h.trans hπ_i.symm)))
        constructor <;> intro <;> omega
      · -- u ∉ {i, j}, v ∉ {i, j}
        exact huv_ord
  have hend : applySwaps (1 : Equiv.Perm (Fin n)) ts = revPerm n := by
    apply revPerm_of_order
    intro u v
    have h1 := hperm_ord pairs.length le_rfl u v
    have htake : ts.take pairs.length = ts := List.take_of_length_le (by rw [hts_len, hpairs_len])
    rw [htake] at h1
    rw [h1]
    simp only [ltAt, List.take_length]
    constructor
    · rintro (⟨h_lt, hnot⟩ | ⟨h_gt, _⟩)
      · exact absurd ((hpairs_mem (u, v)).mpr h_lt) hnot
      · exact h_gt
    · intro h_gt
      exact Or.inr ⟨h_gt, (hpairs_mem (v, u)).mpr h_gt⟩
  have hbound := allowable_critical_bound n k hk ts hend hts_len
  have hcrit_eq : criticalCount n k ts = directedLE q (k - 1) := by
    rw [criticalCount_eq_card]
    let f : Fin ts.length → Fin n × Fin n := fun t =>
      let p_t := pairs[t.1]'(by rw [hpairs_len, ← hts_len]; exact t.2)
      if leftCount q p_t.2 p_t.1 ≤ k - 1 then (p_t.2, p_t.1) else (p_t.1, p_t.2)
    refine Finset.card_bij (fun t _ => f t) ?_ ?_ ?_
    · intro t ht
      have hcrit := (Finset.mem_filter.mp ht).2
      simp only [isCritical, decide_eq_true_eq] at hcrit
      have ht_p : t.1 < pairs.length := by rw [hpairs_len, ← hts_len]; exact t.2
      have hpos := hpos_spec t.1 ht_p
      have hts_eq : ts[t.1] = leftCount q (pairs[t.1]).2 (pairs[t.1]).1 := by
        rw [hts_get t.1 ht_p, hpos.1]
      have hij : (pairs[t.1]).1 < (pairs[t.1]).2 := (hpairs_mem pairs[t.1]).mp (List.getElem_mem _)
      have hsum := leftCount_swap q hgp hij.ne'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      split_ifs with hle
      · exact ⟨hij.ne', hle⟩
      · refine ⟨hij.ne, ?_⟩
        change ¬ leftCount q (pairs[t.1]).2 (pairs[t.1]).1 ≤ k - 1 at hle
        change leftCount q (pairs[t.1]).1 (pairs[t.1]).2 ≤ k - 1
        rw [hts_eq] at hcrit
        rcases hcrit with h1 | h2 <;> omega
    · intro t₁ ht₁ t₂ ht₂ heq
      have ht1_p : t₁.1 < pairs.length := by rw [hpairs_len, ← hts_len]; exact t₁.2
      have ht2_p : t₂.1 < pairs.length := by rw [hpairs_len, ← hts_len]; exact t₂.2
      have hij1 : (pairs[t₁.1]).1 < (pairs[t₁.1]).2 := (hpairs_mem pairs[t₁.1]).mp (List.getElem_mem _)
      have hij2 : (pairs[t₂.1]).1 < (pairs[t₂.1]).2 := (hpairs_mem pairs[t₂.1]).mp (List.getElem_mem _)
      have heq_p : pairs[t₁.1] = pairs[t₂.1] := by
        dsimp only [f] at heq
        split_ifs at heq with h1 h2 h2
        · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
        · exfalso
          have hfst : (pairs[t₁.1]).2 = (pairs[t₂.1]).1 := congrArg Prod.fst heq
          have hsnd : (pairs[t₁.1]).1 = (pairs[t₂.1]).2 := congrArg Prod.snd heq
          exact absurd (hij1.trans (hfst ▸ hij2)) (by rw [hsnd]; exact lt_irrefl _)
        · exfalso
          have hfst : (pairs[t₁.1]).1 = (pairs[t₂.1]).2 := congrArg Prod.fst heq
          have hsnd : (pairs[t₁.1]).2 = (pairs[t₂.1]).1 := congrArg Prod.snd heq
          exact absurd (hij1.trans (hsnd ▸ hij2)) (by rw [hfst]; exact lt_irrefl _)
        · exact heq
      have := (List.nodup_iff_injective_getElem.mp hpairs_nd)
        (a₁ := ⟨t₁.1, ht1_p⟩) (a₂ := ⟨t₂.1, ht2_p⟩) heq_p
      have hval := congrArg Fin.val this
      dsimp only at hval
      exact Fin.ext hval
    · intro uv huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
      rcases lt_or_gt_of_ne huv.1 with h_lt | h_gt
      · obtain ⟨idx, hidx_len, hidx_eq⟩ := List.mem_iff_getElem.mp ((hpairs_mem uv).mpr h_lt)
        have hidx_ts : idx < ts.length := by rw [hts_len, ← hpairs_len]; exact hidx_len
        let t : Fin ts.length := ⟨idx, hidx_ts⟩
        have hpos := hpos_spec idx hidx_len
        have hts_eq : ts[idx] = leftCount q uv.2 uv.1 := by
          rw [hts_get idx hidx_len, hpos.1, hidx_eq]
        have hsum := leftCount_swap q hgp huv.1.symm
        have hnot_le : ¬ leftCount q uv.2 uv.1 ≤ k - 1 := by omega
        have ht_mem : t ∈ Finset.univ.filter fun t : Fin ts.length => isCritical n k ts[t.1] = true := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCritical, decide_eq_true_eq]
          right; change n - 1 - k ≤ ts[idx]; omega
        refine ⟨t, ht_mem, ?_⟩
        dsimp only [f]
        simp only [t, hidx_eq, hnot_le, ↓reduceIte]
      · obtain ⟨idx, hidx_len, hidx_eq⟩ := List.mem_iff_getElem.mp ((hpairs_mem (uv.2, uv.1)).mpr h_gt)
        have hidx_ts : idx < ts.length := by rw [hts_len, ← hpairs_len]; exact hidx_len
        let t : Fin ts.length := ⟨idx, hidx_ts⟩
        have hpos := hpos_spec idx hidx_len
        have hts_eq : ts[idx] = leftCount q uv.1 uv.2 := by
          rw [hts_get idx hidx_len, hpos.1, hidx_eq]
        have ht_mem : t ∈ Finset.univ.filter fun t : Fin ts.length => isCritical n k ts[t.1] = true := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCritical, decide_eq_true_eq]
          left; change ts[idx] < k; omega
        refine ⟨t, ht_mem, ?_⟩
        dsimp only [f]
        simp only [t, hidx_eq, huv.2, ↓reduceIte]
  omega

end SlopeSweep

section QuadrupleCounting

open RectilinearCrossing

private theorem mem_normalized (a b : Plane) {A B : ℝ} (h : 0 < A * B) :
    (A + B)⁻¹ • (A • a + B • b) ∈ segment ℝ a b := by
  have hs : A + B ≠ 0 := by
    rcases mul_pos_iff.mp h with hh | hh <;> linarith
  have hdiv {X Y : ℝ} (hxy : 0 < X * Y) : 0 ≤ X / (X + Y) := by
    rcases mul_pos_iff.mp hxy with hh | hh
    · exact div_nonneg hh.1.le (add_nonneg hh.1.le hh.2.le)
    · exact div_nonneg_of_nonpos hh.1.le (add_nonpos hh.1.le hh.2.le)
  refine ⟨A / (A + B), B / (A + B), hdiv h, ?_, ?_, ?_⟩
  · simpa [add_comm B A] using hdiv (by simpa [mul_comm] using h : 0 < B * A)
  · rw [← add_div, div_self hs]
  · simp [smul_add, smul_smul, div_eq_inv_mul]

private theorem meet {a b c d : Plane} {A B C D : ℝ}
    (hab : 0 < A * B) (hcd : 0 < C * D) (hs : A + B + C + D = 0)
    (hv : A • a + B • b + C • c + D • d = 0) :
    (segment ℝ a b ∩ segment ℝ c d).Nonempty := by
  refine ⟨_, mem_normalized a b hab, ?_⟩
  have hsum : C + D = -(A + B) := by linarith
  have hvec : C • c + D • d = -(A • a + B • b) := by
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = A • a + B • b + C • c + D • d := by abel
      _ = 0 := hv
  simpa only [hsum, hvec, inv_neg, neg_smul, smul_neg, neg_neg] using mem_normalized c d hcd

private theorem positive_quad_in {n : ℕ} (p : Fin n → Plane) {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hp : 0 < orient (p a) (p b) (p c) * orient (p a) (p b) (p d) *
      orient (p a) (p c) (p d) * orient (p b) (p c) (p d)) :
    ∃ q ∈ crossingPairs p, ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin n)) = {a, b, c, d} := by
  let A := orient (p b) (p c) (p d)
  let B := -orient (p a) (p c) (p d)
  let C := orient (p a) (p b) (p d)
  let D := -orient (p a) (p b) (p c)
  have hs : A + B + C + D = 0 := by simp only [A, B, C, D, orient]; ring
  have hv : A • p a + B • p b + C • p c + D • p d = 0 := by
    apply Prod.ext <;> simp [A, B, C, D, orient] <;> ring
  have hprod : 0 < A * B * C * D := by dsimp [A, B, C, D]; nlinarith only [hp]
  have pairs : (0 < A * B ∧ 0 < C * D) ∨ (0 < A * C ∧ 0 < B * D) ∨
      (0 < A * D ∧ 0 < B * C) := by
    simp only [mul_pos_iff, mul_neg_iff] at hprod ⊢
    tauto
  rcases pairs with h | h | h
  · refine ⟨(a, b, c, d), ⟨hab, hcd, hab.trans hbc, hbc.ne, (hbc.trans hcd).ne, meet h.1 h.2 hs hv⟩, rfl⟩
  · refine ⟨(a, c, b, d), ⟨hab.trans hbc, hbc.trans hcd, hab, hbc.ne', hcd.ne,
      meet h.1 h.2 (by linarith) ?_⟩, ?_⟩
    · convert hv using 1; abel
    · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine ⟨(a, d, b, c), ⟨hab.trans (hbc.trans hcd), hbc, hab, (hbc.trans hcd).ne', hcd.ne',
      meet h.1 h.2 (by linarith) ?_⟩, ?_⟩
    · convert hv using 1; abel
    · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private def ori4 (b012 b013 b023 b123 : Bool) (i j k : Fin 4) : Bool :=
  match i, j, k with
  | 0, 1, 2 => b012
  | 0, 1, 3 => b013
  | 0, 2, 1 => !b012
  | 0, 2, 3 => b023
  | 0, 3, 1 => !b013
  | 0, 3, 2 => !b023
  | 1, 0, 2 => !b012
  | 1, 0, 3 => !b013
  | 1, 2, 0 => b012
  | 1, 2, 3 => b123
  | 1, 3, 0 => b013
  | 1, 3, 2 => !b123
  | 2, 0, 1 => b012
  | 2, 0, 3 => !b023
  | 2, 1, 0 => !b012
  | 2, 1, 3 => !b123
  | 2, 3, 0 => b023
  | 2, 3, 1 => b123
  | 3, 0, 1 => b013
  | 3, 0, 2 => b023
  | 3, 1, 0 => !b013
  | 3, 1, 2 => b123
  | 3, 2, 0 => !b023
  | 3, 2, 1 => !b123
  | _, _, _ => false

private def quadLeftSet (b012 b013 b023 b123 : Bool) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun uv : Fin 4 × Fin 4 =>
    uv.1 ≠ uv.2 ∧ ∀ w : Fin 4, w ≠ uv.1 → w ≠ uv.2 → ori4 b012 b013 b023 b123 uv.1 uv.2 w = true

private lemma quadLeftSet_card_bound (b012 b013 b023 b123 : Bool) :
    (quadLeftSet b012 b013 b023 b123).card ≤ 3 + if !(xor b012 (xor b013 (xor b023 b123))) then 1 else 0 := by
  revert b012 b013 b023 b123
  decide

private lemma prod_pos_of_xor_false {x1 x2 x3 x4 : ℝ} (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) (h3 : x3 ≠ 0) (h4 : x4 ≠ 0)
    (hxor : xor (decide (0 < x1)) (xor (decide (0 < x2)) (xor (decide (0 < x3)) (decide (0 < x4)))) = false) :
    0 < x1 * x2 * x3 * x4 := by
  have hneg : ∀ x : ℝ, x < 0 → decide (0 < x) = false := fun x hx => decide_eq_false (not_lt.mpr hx.le)
  have hpos : ∀ x : ℝ, 0 < x → decide (0 < x) = true := fun x hx => decide_eq_true hx
  rcases lt_or_gt_of_ne h1 with h1' | h1' <;>
  rcases lt_or_gt_of_ne h2 with h2' | h2' <;>
  rcases lt_or_gt_of_ne h3 with h3' | h3' <;>
  rcases lt_or_gt_of_ne h4 with h4' | h4'
  all_goals
    try (rw [hneg _ ‹x1 < 0›] at hxor)
    try (rw [hpos _ ‹0 < x1›] at hxor)
    try (rw [hneg _ ‹x2 < 0›] at hxor)
    try (rw [hpos _ ‹0 < x2›] at hxor)
    try (rw [hneg _ ‹x3 < 0›] at hxor)
    try (rw [hpos _ ‹0 < x3›] at hxor)
    try (rw [hneg _ ‹x4 < 0›] at hxor)
    try (rw [hpos _ ‹0 < x4›] at hxor)
    try (exfalso; revert hxor; decide)
  all_goals
    rw [show x1 * x2 * x3 * x4 = (x1 * x2) * (x3 * x4) by ring]
    rcases lt_or_gt_of_ne (mul_ne_zero h1 h2) with h12 | h12 <;>
    rcases lt_or_gt_of_ne (mul_ne_zero h3 h4) with h34 | h34 <;>
    nlinarith

private lemma orient_swap_ac (a b c : Plane) : orient a b c = -orient c b a := by
  simp only [orient]; ring

private lemma orient_rot (a b c : Plane) : orient a b c = orient b c a := by
  simp only [orient]; ring

private lemma orient_neg_iff {x : ℝ} (hx : x ≠ 0) : (0 < -x) ↔ (decide (0 < x) = false) := by
  simp only [decide_eq_false_iff_not, not_lt]
  constructor <;> intro h
  · linarith
  · exact lt_of_le_of_ne (by linarith) (neg_ne_zero.mpr hx).symm

private lemma orient_pos_iff_ori4 {n : ℕ} {p : Fin n → Plane}
    (hgp : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0)
    (f : Fin 4 → Fin n) (hf : StrictMono f) (u v w : Fin 4) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (0 < orient (p (f u)) (p (f v)) (p (f w))) ↔
      ori4 (decide (0 < orient (p (f 0)) (p (f 1)) (p (f 2))))
           (decide (0 < orient (p (f 0)) (p (f 1)) (p (f 3))))
           (decide (0 < orient (p (f 0)) (p (f 2)) (p (f 3))))
           (decide (0 < orient (p (f 1)) (p (f 2)) (p (f 3)))) u v w = true := by
  have hne : ∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z → orient (p (f x)) (p (f y)) (p (f z)) ≠ 0 :=
    fun x y z h1 h2 h3 => hgp (f x) (f y) (f z) (hf.injective.ne h1) (hf.injective.ne h2) (hf.injective.ne h3)
  have h012 := hne 0 1 2 (by decide) (by decide) (by decide)
  have h013 := hne 0 1 3 (by decide) (by decide) (by decide)
  have h023 := hne 0 2 3 (by decide) (by decide) (by decide)
  have h123 := hne 1 2 3 (by decide) (by decide) (by decide)
  have hiff : ∀ x : ℝ, (0 < x) ↔ (decide (0 < x) = true) := fun x => by by_cases hx : 0 < x <;> simp [hx]
  have hfin : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases hfin u with rfl | rfl | rfl | rfl <;>
  rcases hfin v with rfl | rfl | rfl | rfl <;>
  rcases hfin w with rfl | rfl | rfl | rfl
  all_goals
    try (exfalso; exact huv rfl)
    try (exfalso; exact huw rfl)
    try (exfalso; exact hvw rfl)
  all_goals
    dsimp only [ori4]
    simp only [Bool.not_eq_true']
    first
    | exact hiff _
    | ((conv_lhs => rw [show orient _ _ _ = orient (p (f 0)) (p (f 1)) (p (f 2)) by simp only [orient]; ring]); exact hiff _)
    | ((conv_lhs => rw [show orient _ _ _ = orient (p (f 0)) (p (f 1)) (p (f 3)) by simp only [orient]; ring]); exact hiff _)
    | ((conv_lhs => rw [show orient _ _ _ = orient (p (f 0)) (p (f 2)) (p (f 3)) by simp only [orient]; ring]); exact hiff _)
    | ((conv_lhs => rw [show orient _ _ _ = orient (p (f 1)) (p (f 2)) (p (f 3)) by simp only [orient]; ring]); exact hiff _)
    | ((conv_lhs => rw [show orient _ _ _ = -orient (p (f 0)) (p (f 1)) (p (f 2)) by simp only [orient]; ring]); exact orient_neg_iff h012)
    | ((conv_lhs => rw [show orient _ _ _ = -orient (p (f 0)) (p (f 1)) (p (f 3)) by simp only [orient]; ring]); exact orient_neg_iff h013)
    | ((conv_lhs => rw [show orient _ _ _ = -orient (p (f 0)) (p (f 2)) (p (f 3)) by simp only [orient]; ring]); exact orient_neg_iff h023)
    | ((conv_lhs => rw [show orient _ _ _ = -orient (p (f 1)) (p (f 2)) (p (f 3)) by simp only [orient]; ring]); exact orient_neg_iff h123)

private lemma four_card_sort {n : ℕ} (S : Finset (Fin n)) (hS : S.card = 4) :
    ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ S = {a, b, c, d} := by
  let l := S.sort (· ≤ ·)
  have hl_len : l.length = 4 := by rw [Finset.length_sort, hS]
  have hl_le : l.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hl_nd : l.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hl_sorted : l.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hl_le ⊢
    intro i j hi hj hij
    have hle := hl_le i j hi hj hij
    have hne : l[i] ≠ l[j] := fun h =>
      hij.ne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hl_nd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h))
    exact lt_of_le_of_ne hle hne
  have ha : 0 < l.length := by omega
  have hb : 1 < l.length := by omega
  have hc : 2 < l.length := by omega
  have hd : 3 < l.length := by omega
  refine ⟨l[0], l[1], l[2], l[3], ?_, ?_, ?_, ?_⟩
  · exact (List.pairwise_iff_getElem.mp hl_sorted) 0 1 ha hb (by decide)
  · exact (List.pairwise_iff_getElem.mp hl_sorted) 1 2 hb hc (by decide)
  · exact (List.pairwise_iff_getElem.mp hl_sorted) 2 3 hc hd (by decide)
  · ext x
    rw [← Finset.mem_sort (r := (· ≤ ·)), List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, hxi⟩
      have hi' : i < 4 := by rw [← hl_len]; exact hi
      interval_cases i <;> simp [l, ← hxi]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, ha, rfl⟩
      · exact ⟨1, hb, rfl⟩
      · exact ⟨2, hc, rfl⟩
      · exact ⟨3, hd, rfl⟩

theorem sum_choose2_leftCount_le {n : ℕ} (p : Fin n → Plane) (hp : GeneralPosition p) :
    ∑ uv ∈ Finset.univ.filter (fun uv : Fin n × Fin n => uv.1 ≠ uv.2),
      Nat.choose (leftCount p uv.1 uv.2) 2 ≤ 3 * Nat.choose n 4 + crossings p := by
  classical
  have hgp : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0 :=
    fun a b c h1 h2 h3 => orient_ne_zero (hp.1.ne h1) (hp.2 a b c h1 h2 h3)
  let P2 : Finset (Fin n × Fin n) := Finset.univ.filter (fun uv : Fin n × Fin n => uv.1 ≠ uv.2)
  let Q4 : Finset (Finset (Fin n)) := Finset.univ.powersetCard 4
  let R : Finset ((Fin n × Fin n) × Finset (Fin n)) :=
    (P2 ×ˢ Q4).filter fun x =>
      x.1.1 ∈ x.2 ∧ x.1.2 ∈ x.2 ∧ ∀ w ∈ x.2, w ≠ x.1.1 → w ≠ x.1.2 → 0 < orient (p x.1.1) (p x.1.2) (p w)
  have h_lhs : ∑ uv ∈ P2, Nat.choose (leftCount p uv.1 uv.2) 2 = R.card := by
    have h_fib : ∀ uv ∈ P2, (R.filter fun x => x.1 = uv).card = Nat.choose (leftCount p uv.1 uv.2) 2 := by
      intro uv huv
      have huv_ne : uv.1 ≠ uv.2 := (Finset.mem_filter.mp huv).2
      rw [leftCount, ← Finset.card_powersetCard]
      refine Finset.card_bij (fun x _ => x.2 \ {uv.1, uv.2}) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        rcases hx with ⟨hxR, hxeq⟩
        subst hxeq
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hxR
        rcases hxR with ⟨⟨_, _, hS_card⟩, huS, hvS, h_ori⟩
        rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro w hw
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, h_ori w hw.1 (fun h => hw.2 (Or.inl h)) (fun h => hw.2 (Or.inr h))⟩
        · have hsub : {x.1.1, x.1.2} ⊆ x.2 := Finset.insert_subset_iff.mpr ⟨huS, Finset.singleton_subset_iff.mpr hvS⟩
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair huv_ne, hS_card]
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_filter] at hx₁ hx₂
        rcases hx₁ with ⟨hx1R, hx1eq⟩
        rcases hx₂ with ⟨hx2R, hx2eq⟩
        rw [Finset.mem_filter] at hx1R hx2R
        have hu1 : uv.1 ∈ x₁.2 := hx1eq ▸ hx1R.2.1
        have hv1 : uv.2 ∈ x₁.2 := hx1eq ▸ hx1R.2.2.1
        have hu2 : uv.1 ∈ x₂.2 := hx2eq ▸ hx2R.2.1
        have hv2 : uv.2 ∈ x₂.2 := hx2eq ▸ hx2R.2.2.1
        have hsub1 : {uv.1, uv.2} ⊆ x₁.2 := Finset.insert_subset_iff.mpr ⟨hu1, Finset.singleton_subset_iff.mpr hv1⟩
        have hsub2 : {uv.1, uv.2} ⊆ x₂.2 := Finset.insert_subset_iff.mpr ⟨hu2, Finset.singleton_subset_iff.mpr hv2⟩
        have hS_eq : x₁.2 = x₂.2 := by
          rw [← Finset.union_sdiff_of_subset hsub1, ← Finset.union_sdiff_of_subset hsub2, heq]
        exact Prod.ext (hx1eq.trans hx2eq.symm) hS_eq
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        rcases hT with ⟨hT_sub, hT_card⟩
        have huT : uv.1 ∉ T := fun h => by
          have := (Finset.mem_filter.mp (hT_sub h)).2
          rw [orient_self_left] at this; exact lt_irrefl 0 this
        have hvT : uv.2 ∉ T := fun h => by
          have := (Finset.mem_filter.mp (hT_sub h)).2
          rw [orient_self_right] at this; exact lt_irrefl 0 this
        let S : Finset (Fin n) := insert uv.1 (insert uv.2 T)
        have hS_card : S.card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hvT, hT_card]
          simp only [Finset.mem_insert, not_or]; exact ⟨huv_ne, huT⟩
        refine ⟨(uv, S), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨huv, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩⟩,
          Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩, rfl⟩, ?_⟩
        · intro w hw hwu hwv
          simp only [S, Finset.mem_insert] at hw
          rcases hw with rfl | rfl | hwT
          · exact absurd rfl hwu
          · exact absurd rfl hwv
          · exact (Finset.mem_filter.mp (hT_sub hwT)).2
        · ext w
          simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · rintro ⟨rfl | rfl | hwT, h1, h2⟩
            · exact absurd rfl h1
            · exact absurd rfl h2
            · exact hwT
          · intro hwT
            exact ⟨Or.inr (Or.inr hwT), fun h => huT (h ▸ hwT), fun h => hvT (h ▸ hwT)⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := P2)]
    · refine Finset.sum_congr rfl fun uv huv => (h_fib uv huv).symm
    · intro x hx; exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
  let hfin : (crossingPairs p).Finite := Set.toFinite (crossingPairs p)
  let cpFin : Finset (Fin n × Fin n × Fin n × Fin n) := hfin.toFinset
  let quadOf (q : Fin n × Fin n × Fin n × Fin n) : Finset (Fin n) := {q.1, q.2.1, q.2.2.1, q.2.2.2}
  let crossingQuads : Finset (Finset (Fin n)) := cpFin.image quadOf
  have h_cross_le : crossingQuads.card ≤ crossings p := by
    rw [crossings, Set.ncard_eq_toFinset_card _ hfin]
    exact Finset.card_image_le
  have h_rhs : R.card ≤ ∑ S ∈ Q4, (3 + if S ∈ crossingQuads then 1 else 0) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Q4)]
    · refine Finset.sum_le_sum fun S hS => ?_
      have hS_card : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
      obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := four_card_sort S hS_card
      let f : Fin 4 → Fin n := ![a, b, c, d]
      have hf : StrictMono f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢ <;>
          first | exact absurd hij (by decide) | exact hab | exact hbc | exact hcd |
                  exact hab.trans hbc | exact hbc.trans hcd | exact hab.trans (hbc.trans hcd)
      let b012 := decide (0 < orient (p a) (p b) (p c))
      let b013 := decide (0 < orient (p a) (p b) (p d))
      let b023 := decide (0 < orient (p a) (p c) (p d))
      let b123 := decide (0 < orient (p b) (p c) (p d))
      let g : Fin 4 × Fin 4 → (Fin n × Fin n) × Finset (Fin n) := fun uv => ((f uv.1, f uv.2), {a, b, c, d})
      have h_sub : (R.filter fun x => x.2 = {a, b, c, d}) ⊆ (quadLeftSet b012 b013 b023 b123).image g := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rcases hx with ⟨hxR, hxS⟩
        rw [Finset.mem_filter, Finset.mem_product] at hxR
        rcases hxR with ⟨⟨huvP, _⟩, huS, hvS, h_ori⟩
        have huv_ne : x.1.1 ≠ x.1.2 := (Finset.mem_filter.mp huvP).2
        rw [hxS] at huS hvS h_ori
        have hf_mem : ∀ z ∈ ({a, b, c, d} : Finset (Fin n)), ∃ i : Fin 4, f i = z := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        obtain ⟨iu, hiu⟩ := hf_mem x.1.1 huS
        obtain ⟨iv, hiv⟩ := hf_mem x.1.2 hvS
        refine Finset.mem_image.mpr ⟨(iu, iv), ?_, ?_⟩
        · rw [quadLeftSet, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun heq => huv_ne (hiu.symm.trans (congrArg f heq |>.trans hiv)), ?_⟩
          intro w hwu hwv
          have hwS : f w ∈ ({a, b, c, d} : Finset (Fin n)) := by
            fin_cases w <;> simp [f]
          have h1 := h_ori (f w) hwS (fun h => hwu (hf.injective (h.trans hiu.symm)))
            (fun h => hwv (hf.injective (h.trans hiv.symm)))
          rw [← hiu, ← hiv] at h1
          exact (orient_pos_iff_ori4 hgp f hf iu iv w (fun h => huv_ne (hiu.symm.trans (congrArg f h |>.trans hiv))) hwu.symm hwv.symm).mp h1
        · exact Prod.ext (Prod.ext hiu hiv) hxS.symm
      have h_fib_le : (R.filter fun x => x.2 = {a, b, c, d}).card ≤ (quadLeftSet b012 b013 b023 b123).card :=
        (Finset.card_le_card h_sub).trans Finset.card_image_le
      have h_qbound := quadLeftSet_card_bound b012 b013 b023 b123
      have h_cross_if : (if !(xor b012 (xor b013 (xor b023 b123))) then 1 else 0) ≤
          if ({a, b, c, d} : Finset (Fin n)) ∈ crossingQuads then 1 else 0 := by
        split_ifs with hxor hmem
        · exact le_rfl
        · exfalso
          have hxor' : xor b012 (xor b013 (xor b023 b123)) = false := by
            simpa using hxor
          have hprod : 0 < orient (p a) (p b) (p c) * orient (p a) (p b) (p d) *
              orient (p a) (p c) (p d) * orient (p b) (p c) (p d) :=
            prod_pos_of_xor_false (hgp a b c hab.ne (hab.trans hbc).ne hbc.ne)
              (hgp a b d hab.ne (hab.trans (hbc.trans hcd)).ne (hbc.trans hcd).ne)
              (hgp a c d (hab.trans hbc).ne (hab.trans (hbc.trans hcd)).ne hcd.ne)
              (hgp b c d hbc.ne (hbc.trans hcd).ne hcd.ne) hxor'
          obtain ⟨q, hq_mem, hq_eq⟩ := positive_quad_in p hab hbc hcd hprod
          exact hmem (Finset.mem_image.mpr ⟨q, hfin.mem_toFinset.mpr hq_mem, hq_eq⟩)
        · exact Nat.zero_le _
        · exact le_rfl
      omega
    · intro x hx; exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
  have h_sum_rhs : ∑ S ∈ Q4, (3 + if S ∈ crossingQuads then 1 else 0) ≤ 3 * Nat.choose n 4 + crossings p := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      show Q4.card = Nat.choose n 4 from by simp [Q4], mul_comm (Nat.choose n 4) 3]
    have h_ind : (∑ S ∈ Q4, if S ∈ crossingQuads then 1 else 0) ≤ crossingQuads.card := by
      rw [← Finset.card_filter]
      exact Finset.card_le_card fun S hS => (Finset.mem_filter.mp hS).2
    omega
  rw [h_lhs]
  exact h_rhs.trans h_sum_rhs

end QuadrupleCounting


section HararyHill

open RectilinearCrossing

private lemma card_P2 (n : ℕ) :
    (Finset.univ.filter (fun uv : Fin n × Fin n => uv.1 ≠ uv.2)).card = n * (n - 1) := by
  have heq : Finset.univ.filter (fun uv : Fin n × Fin n => uv.1 ≠ uv.2) =
      (Finset.univ : Finset (Fin n)).offDiag := by
    ext uv
    simp [Finset.mem_offDiag]
  rw [heq, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  rcases n with _ | n
  · rfl
  · simp [Nat.mul_succ]

private lemma two_dvd_mul_succ (k : ℕ) : 2 ∣ k * (k + 1) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (m + m + 1), by ring⟩
  · exact ⟨(2 * m + 1) * (m + 1), by ring⟩

private lemma two_mul_choose_two (k : ℕ) : 2 * Nat.choose k 2 = k * (k - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel']
  rcases k with _ | k
  · simp
  · simpa [Nat.succ_sub_one, mul_comm] using two_dvd_mul_succ k

private lemma w_step (n k : ℕ) (hk : 2 * k ≤ n - 3) (hn : 3 ≤ n) :
    Nat.choose k 2 + Nat.choose (n - 2 - k) 2 =
      Nat.choose (k + 1) 2 + Nat.choose (n - 2 - (k + 1)) 2 + (n - 3 - 2 * k) := by
  have h1 : Nat.choose (k + 1) 2 = Nat.choose k 2 + k := by
    rw [Nat.choose_succ_succ k 1, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]; omega
  have h2 : Nat.choose (n - 2 - k) 2 = Nat.choose (n - 2 - (k + 1)) 2 + (n - 3 - k) := by
    have hsub : n - 2 - k = (n - 2 - (k + 1)) + 1 := by omega
    rw [hsub, Nat.choose_succ_succ _ 1, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
    omega
  omega

private lemma w_ge_telescoping (n a : ℕ) (hn : 4 ≤ n) (ha : a ≤ (n - 4) / 2 + 1) :
    Nat.choose a 2 + Nat.choose (n - 2 - a) 2 =
      Nat.choose ((n - 4) / 2 + 1) 2 + Nat.choose (n - 2 - ((n - 4) / 2 + 1)) 2 +
        ∑ k ∈ Finset.range ((n - 4) / 2 + 1), (n - 3 - 2 * k) * (if a ≤ k then 1 else 0) := by
  set m := (n - 4) / 2
  have hd : ∀ d : ℕ, ∀ x ≤ m + 1, m + 1 - x = d →
      Nat.choose x 2 + Nat.choose (n - 2 - x) 2 =
        Nat.choose (m + 1) 2 + Nat.choose (n - 2 - (m + 1)) 2 +
          ∑ k ∈ Finset.range (m + 1), (n - 3 - 2 * k) * (if x ≤ k then 1 else 0) := by
    intro d
    induction d with
    | zero =>
      intro x hx hdx
      have hxm : x = m + 1 := by omega
      subst hxm
      have hzero : ∑ k ∈ Finset.range (m + 1), (n - 3 - 2 * k) * (if m + 1 ≤ k then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        simp [show ¬(m + 1 ≤ k) by omega]
      rw [hzero, add_zero]
    | succ d ih =>
      intro x hx hdx
      have hx_le : x ≤ m := by omega
      have h_ih := ih (x + 1) (by omega) (by omega)
      have h_step := w_step n x (by omega) (by omega)
      have hsum : ∑ k ∈ Finset.range (m + 1), (n - 3 - 2 * k) * (if x ≤ k then 1 else 0) =
          (n - 3 - 2 * x) + ∑ k ∈ Finset.range (m + 1), (n - 3 - 2 * k) * (if x + 1 ≤ k then 1 else 0) := by
        have hsplit : ∀ k ∈ Finset.range (m + 1),
            (n - 3 - 2 * k) * (if x ≤ k then 1 else 0) =
              (if k = x then n - 3 - 2 * x else 0) + (n - 3 - 2 * k) * (if x + 1 ≤ k then 1 else 0) := by
          intro k _
          by_cases hkx : k = x
          · subst hkx; simp
          · have hlt : x ≤ k ↔ x + 1 ≤ k := by omega
            simp [hkx, hlt]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
        congr 1
        simp [Finset.sum_ite_eq', show x ∈ Finset.range (m + 1) from Finset.mem_range.mpr (by omega)]
      omega
  exact hd (m + 1 - a) a ha rfl

private lemma w_telescoping (n j : ℕ) (hn : 4 ≤ n) (hj : j ≤ n - 2) :
    Nat.choose j 2 + Nat.choose (n - 2 - j) 2 =
      Nat.choose ((n - 4) / 2 + 1) 2 + Nat.choose (n - 2 - ((n - 4) / 2 + 1)) 2 +
        ∑ k ∈ Finset.range ((n - 4) / 2 + 1),
          (n - 3 - 2 * k) * ((if j ≤ k then 1 else 0) + (if n - 2 - j ≤ k then 1 else 0)) := by
  set m := (n - 4) / 2
  by_cases hj1 : j ≤ m
  · have h_other : ∀ k ∈ Finset.range (m + 1), (if n - 2 - j ≤ k then 1 else 0) = 0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      simp [show ¬(n - 2 - j ≤ k) by omega]
    have hcongr : ∑ k ∈ Finset.range (m + 1),
          (n - 3 - 2 * k) * ((if j ≤ k then 1 else 0) + (if n - 2 - j ≤ k then 1 else 0)) =
        ∑ k ∈ Finset.range (m + 1), (n - 3 - 2 * k) * (if j ≤ k then 1 else 0) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [h_other k hk, add_zero]
    rw [hcongr]
    exact w_ge_telescoping n j hn (by omega)
  · by_cases hj2 : n - 2 - j ≤ m
    · have h_other : ∀ k ∈ Finset.range (m + 1), (if j ≤ k then 1 else 0) = 0 := by
        intro k hk
        rw [Finset.mem_range] at hk
        simp [show ¬(j ≤ k) by omega]
      have hcongr : ∑ k ∈ Finset.range (m + 1),
            (n - 3 - 2 * k) * ((if j ≤ k then 1 else 0) + (if n - 2 - j ≤ k then 1 else 0)) =
          ∑ k ∈ Finset.range (m + 1), (n - 3 - 2 * k) * (if n - 2 - j ≤ k then 1 else 0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [h_other k hk, zero_add]
      rw [hcongr]
      have hsymm : Nat.choose j 2 + Nat.choose (n - 2 - j) 2 =
          Nat.choose (n - 2 - j) 2 + Nat.choose (n - 2 - (n - 2 - j)) 2 := by
        rw [show n - 2 - (n - 2 - j) = j by omega, add_comm]
      rw [hsymm]
      exact w_ge_telescoping n (n - 2 - j) hn (by omega)
    · have hzero : ∑ k ∈ Finset.range (m + 1),
            (n - 3 - 2 * k) * ((if j ≤ k then 1 else 0) + (if n - 2 - j ≤ k then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        simp [show ¬(j ≤ k) by omega, show ¬(n - 2 - j ≤ k) by omega]
      rw [hzero, add_zero]
      have hcases : j = m + 1 ∨ j = n - 2 - (m + 1) := by omega
      rcases hcases with rfl | rfl
      · rfl
      · rw [show n - 2 - (n - 2 - (m + 1)) = m + 1 by omega, add_comm]

private lemma sum_tri (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), 3 * ((k + 1) * (k + 2)) = (r + 1) * (r + 2) * (r + 3) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma sum_se (r : ℕ) :
    4 * ∑ k ∈ Finset.range (r + 1), (2 * r + 1 - 2 * k) * (3 * ((k + 1) * (k + 2) / 2)) =
      (r + 1) * (r + 2) ^ 2 * (r + 3) := by
  have hmul2 : ∀ m : ℕ,
      2 * ∑ k ∈ Finset.range (m + 1), (2 * m + 1 - 2 * k) * (3 * ((k + 1) * (k + 2) / 2)) =
        ∑ k ∈ Finset.range (m + 1), (2 * m + 1 - 2 * k) * (3 * ((k + 1) * (k + 2))) := by
    intro m
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) := by
      rw [Nat.mul_div_cancel']
      simpa [mul_comm] using two_dvd_mul_succ (k + 1)
    calc
      2 * ((2 * m + 1 - 2 * k) * (3 * ((k + 1) * (k + 2) / 2)))
          = (2 * m + 1 - 2 * k) * (3 * (2 * ((k + 1) * (k + 2) / 2))) := by ring
      _ = (2 * m + 1 - 2 * k) * (3 * ((k + 1) * (k + 2))) := by rw [h2]
  have h2sum : ∀ r : ℕ,
      2 * ∑ k ∈ Finset.range (r + 1), (2 * r + 1 - 2 * k) * (3 * ((k + 1) * (k + 2))) =
        (r + 1) * (r + 2) ^ 2 * (r + 3) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ]
      have hterm : (2 * (r + 1) + 1 - 2 * (r + 1)) * (3 * ((r + 1 + 1) * (r + 1 + 2))) =
          3 * ((r + 2) * (r + 3)) := by
        have : 2 * (r + 1) + 1 - 2 * (r + 1) = 1 := by omega
        rw [this]; ring
      rw [hterm]
      have hshift : ∑ k ∈ Finset.range (r + 1), (2 * (r + 1) + 1 - 2 * k) * (3 * ((k + 1) * (k + 2))) =
          ∑ k ∈ Finset.range (r + 1), (2 * r + 1 - 2 * k) * (3 * ((k + 1) * (k + 2))) +
            2 * ∑ k ∈ Finset.range (r + 1), 3 * ((k + 1) * (k + 2)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hsub : 2 * (r + 1) + 1 - 2 * k = (2 * r + 1 - 2 * k) + 2 := by omega
        rw [hsub]; ring
      rw [hshift, sum_tri]
      nlinarith only [ih]
  calc
    4 * ∑ k ∈ Finset.range (r + 1), (2 * r + 1 - 2 * k) * (3 * ((k + 1) * (k + 2) / 2))
        = 2 * (2 * ∑ k ∈ Finset.range (r + 1), (2 * r + 1 - 2 * k) * (3 * ((k + 1) * (k + 2) / 2))) := by ring
    _ = 2 * ∑ k ∈ Finset.range (r + 1), (2 * r + 1 - 2 * k) * (3 * ((k + 1) * (k + 2))) := by rw [hmul2]
    _ = (r + 1) * (r + 2) ^ 2 * (r + 3) := h2sum r

private lemma choose_four_mul (n : ℕ) :
    24 * Nat.choose n 4 = n * (n - 1) * (n - 2) * (n - 3) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 4
  have h4 : Nat.factorial 4 = 24 := by decide
  rw [h4] at h
  have hd : n.descFactorial 4 = n * (n - 1) * (n - 2) * (n - 3) := by
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
    ring
  linarith

private lemma harary_hill_alg (n : ℕ) (hn : 5 ≤ n) :
    (Nat.choose ((n - 4) / 2 + 1) 2 + Nat.choose (n - 2 - ((n - 4) / 2 + 1)) 2) * (n * (n - 1)) +
      2 * ∑ k ∈ Finset.range ((n - 4) / 2 + 1), (n - 3 - 2 * k) * (3 * ((k + 1) * (k + 2) / 2)) =
      2 * (3 * Nat.choose n 4 + (n / 2) * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) / 4) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
  rcases Nat.even_or_odd (n - 4) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hn_eq : n = 2 * r + 4 := by omega
    subst hn_eq
    have hm : (2 * r + 4 - 4) / 2 = r := by omega
    rw [hm]
    have hw : 2 * (Nat.choose (r + 1) 2 + Nat.choose (2 * r + 4 - 2 - (r + 1)) 2) = 2 * (r * (r + 1)) := by
      have hsub : 2 * r + 4 - 2 - (r + 1) = r + 1 := by omega
      rw [hsub]
      have hc := two_mul_choose_two (r + 1)
      have hsub2 : r + 1 - 1 = r := by omega
      rw [hsub2] at hc
      linarith
    have hsum : 4 * ∑ k ∈ Finset.range (r + 1),
          (2 * r + 4 - 3 - 2 * k) * (3 * ((k + 1) * (k + 2) / 2)) =
        (r + 1) * (r + 2) ^ 2 * (r + 3) := by
      have hcongr : ∑ k ∈ Finset.range (r + 1),
            (2 * r + 4 - 3 - 2 * k) * (3 * ((k + 1) * (k + 2) / 2)) =
          ∑ k ∈ Finset.range (r + 1), (2 * r + 1 - 2 * k) * (3 * ((k + 1) * (k + 2) / 2)) := by
        refine Finset.sum_congr rfl fun k _ => by congr 1
      rw [hcongr]
      exact sum_se r
    have hch : 8 * (3 * Nat.choose (2 * r + 4) 4) =
        (2 * r + 4) * (2 * r + 3) * (2 * r + 2) * (2 * r + 1) := by
      have h := choose_four_mul (2 * r + 4)
      have h1 : 2 * r + 4 - 1 = 2 * r + 3 := by omega
      have h2 : 2 * r + 4 - 2 = 2 * r + 2 := by omega
      have h3 : 2 * r + 4 - 3 = 2 * r + 1 := by omega
      rw [h1, h2, h3] at h
      linarith
    have hn1 : 2 * r + 4 - 1 = 2 * r + 3 := by omega
    have hH : 4 * ((2 * r + 4) / 2 * ((2 * r + 3) / 2) * ((2 * r + 4 - 2) / 2) * ((2 * r + 4 - 3) / 2) / 4) =
        (r + 2) * (r + 1) * (r + 1) * r := by
      have d0 : (2 * r + 4) / 2 = r + 2 := by omega
      have d1 : (2 * r + 3) / 2 = r + 1 := by omega
      have d2 : (2 * r + 4 - 2) / 2 = r + 1 := by omega
      have d3 : (2 * r + 4 - 3) / 2 = r := by omega
      rw [d0, d1, d2, d3, Nat.mul_div_cancel']
      rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(m + 1) * (2 * m + 1) * (2 * m + 1) * m, by ring⟩
      · exact ⟨(2 * m + 3) * (m + 1) * (m + 1) * (2 * m + 1), by ring⟩
    rw [hn1]
    set W := Nat.choose (r + 1) 2 + Nat.choose (2 * r + 4 - 2 - (r + 1)) 2
    set S := ∑ k ∈ Finset.range (r + 1), (2 * r + 4 - 3 - 2 * k) * (3 * ((k + 1) * (k + 2) / 2))
    set C := Nat.choose (2 * r + 4) 4
    set H := (2 * r + 4) / 2 * ((2 * r + 3) / 2) * ((2 * r + 4 - 2) / 2) * ((2 * r + 4 - 3) / 2) / 4
    have hw4 : 4 * (W * ((2 * r + 4) * (2 * r + 3))) =
        2 * (2 * r * (r + 1)) * ((2 * r + 4) * (2 * r + 3)) := by
      calc
        4 * (W * ((2 * r + 4) * (2 * r + 3))) = 2 * (2 * W) * ((2 * r + 4) * (2 * r + 3)) := by ring
        _ = 2 * (2 * (r * (r + 1))) * ((2 * r + 4) * (2 * r + 3)) := by rw [hw]
        _ = 2 * (2 * r * (r + 1)) * ((2 * r + 4) * (2 * r + 3)) := by ring
    calc
      4 * (W * ((2 * r + 4) * (2 * r + 3)) + 2 * S)
          = 4 * (W * ((2 * r + 4) * (2 * r + 3))) + 2 * (4 * S) := by ring
      _ = 2 * (2 * r * (r + 1)) * ((2 * r + 4) * (2 * r + 3)) + 2 * ((r + 1) * (r + 2) ^ 2 * (r + 3)) := by
          rw [hw4, hsum]
      _ = (2 * r + 4) * (2 * r + 3) * (2 * r + 2) * (2 * r + 1) + 2 * ((r + 2) * (r + 1) * (r + 1) * r) := by ring
      _ = 8 * (3 * C) + 2 * (4 * H) := by rw [hch, hH]
      _ = 4 * (2 * (3 * C + H)) := by ring
  · have hn_eq : n = 2 * r + 5 := by omega
    subst hn_eq
    have hm : (2 * r + 5 - 4) / 2 = r := by omega
    rw [hm]
    have hw : 2 * (Nat.choose (r + 1) 2 + Nat.choose (2 * r + 5 - 2 - (r + 1)) 2) = 2 * (r + 1) ^ 2 := by
      have hsub : 2 * r + 5 - 2 - (r + 1) = r + 2 := by omega
      rw [hsub]
      have hc1 := two_mul_choose_two (r + 1)
      have hc2 := two_mul_choose_two (r + 2)
      have s1 : r + 1 - 1 = r := by omega
      have s2 : r + 2 - 1 = r + 1 := by omega
      rw [s1] at hc1; rw [s2] at hc2
      linarith
    have hsum : 4 * ∑ k ∈ Finset.range (r + 1),
          (2 * r + 5 - 3 - 2 * k) * (3 * ((k + 1) * (k + 2) / 2)) =
        (r + 1) * (r + 2) * (r + 3) * (r + 4) := by
      have hcongr : ∑ k ∈ Finset.range (r + 1),
            (2 * r + 5 - 3 - 2 * k) * (3 * ((k + 1) * (k + 2) / 2)) =
          ∑ k ∈ Finset.range (r + 1), (2 * r + 1 - 2 * k) * (3 * ((k + 1) * (k + 2) / 2)) +
            ∑ k ∈ Finset.range (r + 1), 3 * ((k + 1) * (k + 2) / 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hsub : 2 * r + 5 - 3 - 2 * k = (2 * r + 1 - 2 * k) + 1 := by omega
        rw [hsub]; ring
      have h2t : 2 * ∑ k ∈ Finset.range (r + 1), 3 * ((k + 1) * (k + 2) / 2) =
          (r + 1) * (r + 2) * (r + 3) := by
        rw [← sum_tri r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h2 : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) := by
          rw [Nat.mul_div_cancel']
          simpa [mul_comm] using two_dvd_mul_succ (k + 1)
        calc
          2 * (3 * ((k + 1) * (k + 2) / 2)) = 3 * (2 * ((k + 1) * (k + 2) / 2)) := by ring
          _ = 3 * ((k + 1) * (k + 2)) := by rw [h2]
      rw [hcongr]
      have hs := sum_se r
      nlinarith only [hs, h2t]
    have hch : 8 * (3 * Nat.choose (2 * r + 5) 4) =
        (2 * r + 5) * (2 * r + 4) * (2 * r + 3) * (2 * r + 2) := by
      have h := choose_four_mul (2 * r + 5)
      have h1 : 2 * r + 5 - 1 = 2 * r + 4 := by omega
      have h2 : 2 * r + 5 - 2 = 2 * r + 3 := by omega
      have h3 : 2 * r + 5 - 3 = 2 * r + 2 := by omega
      rw [h1, h2, h3] at h
      linarith
    have hn1 : 2 * r + 5 - 1 = 2 * r + 4 := by omega
    have hH : 4 * ((2 * r + 5) / 2 * ((2 * r + 4) / 2) * ((2 * r + 5 - 2) / 2) * ((2 * r + 5 - 3) / 2) / 4) =
        (r + 2) * (r + 2) * (r + 1) * (r + 1) := by
      have d0 : (2 * r + 5) / 2 = r + 2 := by omega
      have d1 : (2 * r + 4) / 2 = r + 2 := by omega
      have d2 : (2 * r + 5 - 2) / 2 = r + 1 := by omega
      have d3 : (2 * r + 5 - 3) / 2 = r + 1 := by omega
      rw [d0, d1, d2, d3, Nat.mul_div_cancel']
      obtain ⟨k, hk⟩ := two_dvd_mul_succ (r + 1)
      have h2 : 2 ∣ (r + 2) * (r + 1) := ⟨k, by rw [← hk]; ring⟩
      obtain ⟨m, hm⟩ := h2
      exact ⟨m * m, by rw [show (r + 2) * (r + 2) * (r + 1) * (r + 1) =
        ((r + 2) * (r + 1)) * ((r + 2) * (r + 1)) by ring, hm]; ring⟩
    rw [hn1]
    set W := Nat.choose (r + 1) 2 + Nat.choose (2 * r + 5 - 2 - (r + 1)) 2
    set S := ∑ k ∈ Finset.range (r + 1), (2 * r + 5 - 3 - 2 * k) * (3 * ((k + 1) * (k + 2) / 2))
    set C := Nat.choose (2 * r + 5) 4
    set H := (2 * r + 5) / 2 * ((2 * r + 4) / 2) * ((2 * r + 5 - 2) / 2) * ((2 * r + 5 - 3) / 2) / 4
    have hw4 : 4 * (W * ((2 * r + 5) * (2 * r + 4))) =
        2 * (2 * (r + 1) ^ 2) * ((2 * r + 5) * (2 * r + 4)) := by
      calc
        4 * (W * ((2 * r + 5) * (2 * r + 4))) = 2 * (2 * W) * ((2 * r + 5) * (2 * r + 4)) := by ring
        _ = 2 * (2 * (r + 1) ^ 2) * ((2 * r + 5) * (2 * r + 4)) := by rw [hw]
    calc
      4 * (W * ((2 * r + 5) * (2 * r + 4)) + 2 * S)
          = 4 * (W * ((2 * r + 5) * (2 * r + 4))) + 2 * (4 * S) := by ring
      _ = 2 * (2 * (r + 1) ^ 2) * ((2 * r + 5) * (2 * r + 4)) + 2 * ((r + 1) * (r + 2) * (r + 3) * (r + 4)) := by
          rw [hw4, hsum]
      _ = (2 * r + 5) * (2 * r + 4) * (2 * r + 3) * (2 * r + 2) + 2 * ((r + 2) * (r + 2) * (r + 1) * (r + 1)) := by ring
      _ = 8 * (3 * C) + 2 * (4 * H) := by rw [hch, hH]
      _ = 4 * (2 * (3 * C + H)) := by ring

public theorem harary_hill_lower (n : ℕ) (hn : 5 ≤ n) :
    LowerBound n ((n / 2) * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) / 4) := by
  classical
  intro p hp
  have hgp : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (p a) (p b) (p c) ≠ 0 :=
    fun a b c h1 h2 h3 => orient_ne_zero (hp.1.ne h1) (hp.2 a b c h1 h2 h3)
  let P2 : Finset (Fin n × Fin n) := Finset.univ.filter (fun uv : Fin n × Fin n => uv.1 ≠ uv.2)
  have h_upper := sum_choose2_leftCount_le p hp
  change ∑ uv ∈ P2, Nat.choose (leftCount p uv.1 uv.2) 2 ≤ 3 * Nat.choose n 4 + crossings p at h_upper
  have h_swap_sum : ∑ uv ∈ P2, Nat.choose (leftCount p uv.2 uv.1) 2 =
      ∑ uv ∈ P2, Nat.choose (leftCount p uv.1 uv.2) 2 := by
    refine Finset.sum_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_ ?_
    · intro uv huv
      rw [Finset.mem_filter] at huv ⊢
      exact ⟨Finset.mem_univ _, huv.2.symm⟩
    · intro uv₁ _ uv₂ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro uv huv
      rw [Finset.mem_filter] at huv
      exact ⟨(uv.2, uv.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.2.symm⟩, rfl⟩
    · intro _ _; rfl
  have h_double : 2 * ∑ uv ∈ P2, Nat.choose (leftCount p uv.1 uv.2) 2 =
      ∑ uv ∈ P2, (Nat.choose (leftCount p uv.1 uv.2) 2 +
        Nat.choose (n - 2 - leftCount p uv.1 uv.2) 2) := by
    rw [two_mul]
    conv_rhs => rw [Finset.sum_add_distrib]
    congr 1
    rw [← h_swap_sum]
    refine Finset.sum_congr rfl fun uv huv => ?_
    have huv_ne : uv.1 ≠ uv.2 := (Finset.mem_filter.mp huv).2
    have hsw := leftCount_swap p hgp huv_ne
    rw [show leftCount p uv.2 uv.1 = n - 2 - leftCount p uv.1 uv.2 by omega]
  set m := (n - 4) / 2
  have h_tele : ∑ uv ∈ P2, (Nat.choose (leftCount p uv.1 uv.2) 2 +
        Nat.choose (n - 2 - leftCount p uv.1 uv.2) 2) =
      (Nat.choose (m + 1) 2 + Nat.choose (n - 2 - (m + 1)) 2) * (n * (n - 1)) +
        2 * ∑ k ∈ Finset.range (m + 1), (n - 3 - 2 * k) * directedLE p k := by
    have h_pt : ∀ uv ∈ P2,
        Nat.choose (leftCount p uv.1 uv.2) 2 + Nat.choose (n - 2 - leftCount p uv.1 uv.2) 2 =
          (Nat.choose (m + 1) 2 + Nat.choose (n - 2 - (m + 1)) 2) +
            ∑ k ∈ Finset.range (m + 1), (n - 3 - 2 * k) *
              ((if leftCount p uv.1 uv.2 ≤ k then 1 else 0) +
               (if n - 2 - leftCount p uv.1 uv.2 ≤ k then 1 else 0)) := by
      intro uv huv
      have huv_ne : uv.1 ≠ uv.2 := (Finset.mem_filter.mp huv).2
      have hsw := leftCount_swap p hgp huv_ne
      exact w_telescoping n (leftCount p uv.1 uv.2) (by omega) (by omega)
    rw [Finset.sum_congr rfl h_pt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      card_P2 n, mul_comm (n * (n - 1)) _]
    congr 1
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h_ind1 : ∑ uv ∈ P2, (if leftCount p uv.1 uv.2 ≤ k then 1 else 0) = directedLE p k := by
      rw [← Finset.card_filter]
      dsimp only [directedLE]
      congr 1
      ext uv
      simp [P2, Finset.mem_filter]
    have h_ind2 : ∑ uv ∈ P2, (if n - 2 - leftCount p uv.1 uv.2 ≤ k then 1 else 0) = directedLE p k := by
      rw [← h_ind1]
      refine Finset.sum_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_ ?_
      · intro uv huv
        rw [Finset.mem_filter] at huv ⊢
        exact ⟨Finset.mem_univ _, huv.2.symm⟩
      · intro uv₁ _ uv₂ _ heq
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro uv huv
        rw [Finset.mem_filter] at huv
        exact ⟨(uv.2, uv.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.2.symm⟩, rfl⟩
      · intro uv huv
        have huv_ne : uv.1 ≠ uv.2 := (Finset.mem_filter.mp huv).2
        have hsw := leftCount_swap p hgp huv_ne
        rw [show n - 2 - leftCount p uv.1 uv.2 = leftCount p uv.2 uv.1 by omega]
    calc
      ∑ uv ∈ P2, (n - 3 - 2 * k) * ((if leftCount p uv.1 uv.2 ≤ k then 1 else 0) +
          (if n - 2 - leftCount p uv.1 uv.2 ≤ k then 1 else 0))
          = (n - 3 - 2 * k) * ∑ uv ∈ P2, ((if leftCount p uv.1 uv.2 ≤ k then 1 else 0) +
              (if n - 2 - leftCount p uv.1 uv.2 ≤ k then 1 else 0)) := by
            rw [Finset.mul_sum]
      _ = (n - 3 - 2 * k) * (2 * directedLE p k) := by
            rw [Finset.sum_add_distrib, h_ind1, h_ind2, ← two_mul]
      _ = 2 * ((n - 3 - 2 * k) * directedLE p k) := by ring
  have h_slope_sum : ∑ k ∈ Finset.range (m + 1), (n - 3 - 2 * k) * (3 * ((k + 1) * (k + 2) / 2)) ≤
      ∑ k ∈ Finset.range (m + 1), (n - 3 - 2 * k) * directedLE p k := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    have h_sb := slope_sweep_critical_bound (by omega) p hp (k + 1) (by omega) (by omega)
    rw [show k + 1 - 1 = k by omega] at h_sb
    exact Nat.mul_le_mul_left _ h_sb
  have h_alg := harary_hill_alg n hn
  change (Nat.choose (m + 1) 2 + Nat.choose (n - 2 - (m + 1)) 2) * (n * (n - 1)) +
      2 * ∑ k ∈ Finset.range (m + 1), (n - 3 - 2 * k) * (3 * ((k + 1) * (k + 2) / 2)) =
    2 * (3 * Nat.choose n 4 + (n / 2) * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) / 4) at h_alg
  have h_final : 2 * (3 * Nat.choose n 4 + (n / 2) * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) / 4) ≤
      2 * (3 * Nat.choose n 4 + crossings p) := by
    calc
      2 * (3 * Nat.choose n 4 + (n / 2) * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) / 4)
          = (Nat.choose (m + 1) 2 + Nat.choose (n - 2 - (m + 1)) 2) * (n * (n - 1)) +
              2 * ∑ k ∈ Finset.range (m + 1), (n - 3 - 2 * k) * (3 * ((k + 1) * (k + 2) / 2)) := h_alg.symm
      _ ≤ (Nat.choose (m + 1) 2 + Nat.choose (n - 2 - (m + 1)) 2) * (n * (n - 1)) +
              2 * ∑ k ∈ Finset.range (m + 1), (n - 3 - 2 * k) * directedLE p k := by
          gcongr
      _ = 2 * ∑ uv ∈ P2, Nat.choose (leftCount p uv.1 uv.2) 2 := by rw [← h_tele, ← h_double]
      _ ≤ 2 * (3 * Nat.choose n 4 + crossings p) := Nat.mul_le_mul_left 2 h_upper
  omega

end HararyHill

end LeapsInBounds.Proofs.RectilinearCrossingHararyHill
