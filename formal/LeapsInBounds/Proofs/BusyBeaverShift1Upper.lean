module

public import LeapsInBounds.Statements.BusyBeaver

/-!
# The one-state busy beaver shift function: `BB(1) ≤ 1`

A one-state machine started on a blank tape reads a blank first. If that
transition halts, the machine halts after one step. Otherwise it goes back to
its only state and moves one cell in a fixed direction, and every cell from the
head onward in that direction is still blank, so it reads a blank again and
repeats the same transition forever, never halting.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BusyBeaverShift1Upper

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

/-- Every one-state machine that halts does so after one step. -/
theorem upper : ShiftUpperBound 1 1 := by
  intro M q k hk
  obtain ⟨hhalt, hbefore⟩ := hk
  rcases hδ : M.δ q false with ⟨w, r, next⟩
  cases next with
  | none =>
    by_contra hlt
    exact hbefore 1 (by omega) (by simp [Machine.run, Machine.step, hδ])
  | some q' =>
    obtain rfl : q' = q := Subsingleton.elim _ _
    rw [(loop M q' w r hδ k).1] at hhalt
    exact absurd hhalt (by simp)

end LeapsInBounds.Proofs.BusyBeaverShift1Upper
