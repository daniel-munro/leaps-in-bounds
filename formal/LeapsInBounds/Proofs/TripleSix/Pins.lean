module
public import LeapsInBounds.Proofs.TripleSix.Nine


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


/-- A bit survives precisely when all pins in this prefix are low. -/
def upperSet (g : ℕ) : ℕ → ℕ
  | 0 => (1 <<< 4096) - 1
  | n+1 => if g.testBit n then upperSet g n &&& columnMask n else upperSet g n

def selected (i g : ℕ) :=
  allTo (fun j => !(g.testBit j) || active i j) 12

def catchAll (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | g :: L => if selected i g then upperSet g 12 ||| catchAll i L else catchAll i L

inductive Defeated (i : ℕ) : List ℕ → Prop
  | nil : Defeated i []
  | next {g L} : Excluded i g → Defeated i L → Defeated i (g :: L)

/-- All candidate low masks have an excluded subset with valid link marks. -/
def RuledOut (i : ℕ) : Prop :=
  ∀ v < 4096, 9 ≤ countTo v 12 →
    ∃ g, Excluded i g ∧ ∀ j, enabled g j = true →
        active i j = true ∧ v.testBit j = true

theorem upper_valid {v g n : ℕ} (small : v < 4096) (hn : n ≤ 12)
    (h : (upperSet g n).testBit v = true) {j : ℕ} (hj : j < n) (p : g.testBit j = true) :
    v.testBit j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upperSet] at h
    split at h
    · rw [Nat.testBit_and,Bool.and_eq_true] at h
      by_cases e : j = n
      · subst j
        have z := checkedBits small
        rw [testBitsAt,Bool.and_eq_true] at z
        rw [← beq_iff_eq.mp (allTo_ok z.2 (show n < 12 by omega))]
        exact h.2
      · exact ih (by omega) h.1 (by omega)
    · rename_i notin
      have e : j ≠ n := by intro he; subst j; exact notin p
      exact ih (by omega) h (by omega)

theorem selected_valid {v i g : ℕ} (small : v < 4096)
    (act : selected i g = true) (h : (upperSet g 12).testBit v = true)
    (j : ℕ) (pin : enabled g j = true) : active i j = true ∧ v.testBit j = true := by
  rw [enabled,Bool.and_eq_true,decide_eq_true_eq] at pin
  have a := allTo_ok act pin.1
  exact ⟨by simpa [pin.2] using a,upper_valid small le_rfl h pin.1 pin.2⟩

theorem one_pin {v i : ℕ} (small : v < 4096) {L : List ℕ}
    (d : Defeated i L) (hit : (catchAll i L).testBit v = true) :
    ∃ g, Excluded i g ∧ ∀ j, enabled g j = true →
        active i j = true ∧ v.testBit j = true := by
  induction d with
  | nil => simp [catchAll] at hit
  | @next g L ex _ ih =>
    rw [catchAll] at hit
    split at hit
    · rename_i yes
      rw [Nat.testBit_or,Bool.or_eq_true] at hit
      rcases hit with h|h
      · exact ⟨g,ex,selected_valid small yes h⟩
      exact ih h
    · exact ih hit

theorem covered {i : ℕ} (L : List ℕ) (d : Defeated i L)
    (test : dense &&& catchAll i L = dense) : RuledOut i := by
  intro v small low
  have z := checkedBits small
  rw [testBitsAt,Bool.and_eq_true,beq_iff_eq] at z
  have hit : (dense &&& catchAll i L).testBit v = true := by
    rw [test,z.1,decide_eq_true low]
  rw [Nat.testBit_and,Bool.and_eq_true] at hit
  exact one_pin small d hit.2
