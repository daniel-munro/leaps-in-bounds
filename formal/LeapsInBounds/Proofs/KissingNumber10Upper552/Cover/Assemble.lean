import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.Check1
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
theorem prow_congr (V : ℕ) (g g' : ℕ → ℕ) : ∀ (c s : ℕ), (∀ i, i < c → g (s + i) = g' (s + i)) →
    prow V g s c = prow V g' s c
  | 0, _, _ => rfl
  | c + 1, s, h => by
    have h0 := h 0 (Nat.succ_pos c)
    simp only [Nat.add_zero] at h0
    have ih := prow_congr V g g' c (s + 1) (fun i hi => by
      have := h (i + 1) (Nat.succ_lt_succ hi)
      rwa [show s + (i + 1) = s + 1 + i by omega] at this)
    simp only [prow, h0, ih]
theorem prow_congr0 (V : ℕ) (g g' : ℕ → ℕ) (c : ℕ) (h : ∀ i, i < c → g i = g' i) :
    prow V g 0 c = prow V g' 0 c :=
  prow_congr V g g' c 0 (fun i hi => by simpa using h i hi)
theorem allB_of_forall (p : ℕ → Bool) : ∀ n, (∀ i, i < n → p i = true) → allB p n = true
  | 0, _ => rfl
  | n + 1, h => by
    rw [allB, Bool.and_eq_true]
    exact ⟨allB_of_forall p n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)⟩
theorem slab_parts {a b : ℕ} {c : Bool} (h : (a == b && c) = true) : a = b ∧ c = true := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h
end LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
