module

public import LeapsInBounds.Statements.BusyBeaver
public import Mathlib.Data.Set.Card

/-!
# The one-state busy beaver ones function: `Σ(1) ≤ 1`

A one-state machine started on a blank tape reads a blank first. If that
transition halts, the machine halts after one step, having written a single
cell, so at most one 1 is on the tape. Otherwise it goes back to its only state
and moves one cell in a fixed direction, and every cell from the head onward in
that direction is still blank, so it reads a blank again and repeats the same
transition forever, never halting.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BusyBeaverOnes1Upper

open LeapsInBounds.BusyBeaver

private theorem run_succ {n : ℕ} (M : Machine n) (q : Fin n) (k : ℕ) :
    M.run q (k + 1) = M.step (M.run q k) :=
  Function.iterate_succ_apply' _ _ _

/-- If the transition on a blank stays in the state, the machine keeps that
state forever, and the tape is blank from the head onward in the direction it
moves. -/
theorem loop (M : Machine 1) (q : Fin 1) (w r : Bool) (h : M.δ q false = (w, r, some q))
    (k : ℕ) :
    (M.run q k).state = some q ∧
      ∀ i : ℤ, (if r then (M.run q k).head ≤ i else i ≤ (M.run q k).head) →
        (M.run q k).tape i = false := by
  induction k with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ k ih =>
    rw [run_succ]
    generalize M.run q k = c at ih ⊢
    obtain ⟨st, hd, tp⟩ := c
    obtain ⟨hs, ht⟩ := ih
    simp only at hs ht
    subst hs
    have hread : tp hd = false := ht hd (by cases r <;> simp)
    simp only [Machine.step, hread, h]
    refine ⟨trivial, fun i hi => ?_⟩
    have hne : i ≠ hd := by cases r <;> simp at hi <;> omega
    rw [Function.update_of_ne hne]
    exact ht i (by cases r <;> simp at hi ⊢ <;> omega)

/-- Every one-state machine that halts leaves at most one 1 on the tape. -/
theorem upper : OnesUpperBound 1 1 := by
  intro M q k hk
  obtain ⟨hhalt, hbefore⟩ := hk
  rcases hδ : M.δ q false with ⟨w, r, next⟩
  cases next with
  | none =>
    have h1 : (M.run q 1).state = none := by simp [Machine.run, Machine.step, hδ]
    have hk1 : k = 1 := by
      rcases Nat.lt_or_ge k 1 with hlt | hge
      · obtain rfl : k = 0 := by omega
        simp [Machine.run] at hhalt
      · by_contra hne
        exact hbefore 1 (by omega) h1
    subst hk1
    have htape : (M.run q 1).tape = Function.update (fun _ => false) 0 w := by
      simp [Machine.run, Machine.step, hδ]
    have hsub : {i : ℤ | (M.run q 1).tape i = true} ⊆ {0} := by
      intro i hi
      simp only [Set.mem_ofPred_eq, htape] at hi
      by_contra hne
      rw [Function.update_of_ne hne] at hi
      exact Bool.false_ne_true hi
    calc (M.run q 1).ones = {i : ℤ | (M.run q 1).tape i = true}.ncard := rfl
      _ ≤ ({0} : Set ℤ).ncard := Set.ncard_le_ncard hsub (Set.finite_singleton 0)
      _ = 1 := Set.ncard_singleton 0
  | some q' =>
    obtain rfl : q' = q := Subsingleton.elim _ _
    rw [(loop M q' w r hδ k).1] at hhalt
    exact absurd hhalt (by simp)

end LeapsInBounds.Proofs.BusyBeaverOnes1Upper
