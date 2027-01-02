module
public import LeapsInBounds.Proofs.TripleSix.Replay


@[expose] public section
namespace LeapsInBounds.Proofs.TripleSix
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 120000


/-- Every selected vertex retains an extension describing the actual blocks. -/
def Compatible (i g : ℕ) (E : Finset ℕ) (s : Live) : Prop :=
  ∀ j, enabled g j = true → ∃ r, Realizes E j (tagOf i j) r ∧ (s j).testBit r = true

section
variable {i g : ℕ} {E : Finset ℕ} {s : Live}

theorem contains_test (ok : Compatible i g E s) {y b : ℕ}
    (pin : enabled g y = true) (small : b < 4096) (bit : b.testBit y = true) :
    ((s y &&& supports i y b = 0) → b ∉ E) ∧
    ((s y &&& supports i y b = s y) → b ∈ E) := by
  obtain ⟨r,v,live⟩ := ok _ pin
  have h : (s y &&& supports i y b).testBit r = true ↔ b ∈ E := by
    rw [Nat.testBit_and,live,Bool.true_and]
    exact v.2 b small bit
  constructor
  · intro t m
    have p := h.mpr m
    rw [t] at p
    simp at p
  · intro t
    apply h.mp
    rw [t]
    exact live

theorem move_ok (ok : Compatible i g E s) (w : ℕ) : Compatible i g E (move i g s w) := by
  intro j hj
  obtain ⟨r,v,live⟩ := ok _ hj
  refine ⟨r,v,?_⟩
  unfold move
  split
  · dsimp only
    split
    · rename_i h
      rw [Bool.and_eq_true,Bool.and_eq_true] at h
      have small : w &&& 4095 < 4096 := lt_of_le_of_lt Nat.and_le_right (by decide)
      have p := contains_test ok h.1.1 small h.1.2
      have z : (supports i j (w &&& 4095)).testBit r = true ↔ w &&& 4095 ∈ E :=
        v.2 _ small h.2
      split
      · rename_i hh
        have f : (supports i j (w &&& 4095)).testBit r = false :=
          Bool.eq_false_iff.mpr (fun t => p.1 (beq_iff_eq.mp hh) (z.mp t))
        rw [Nat.testBit_xor,Nat.testBit_and,live,f]
        rfl
      · split
        · rename_i hh
          rw [Nat.testBit_and,live,z.mpr (p.2 (beq_iff_eq.mp hh))]
          rfl
        · exact live
    · exact live
  · exact live

theorem moves_ok (ok : Compatible i g E s) (n w : ℕ) :
    Compatible i g E (runMoves i g n w s) := by
  induction n generalizing w s with
  | zero => exact ok
  | succ n ih => rw [runMoves]; exact ih (move_ok ok _) _

theorem split_ok (ok : Compatible i g E s) (j r : ℕ) :
    Compatible i g E (replaceAt s j (1 <<< r)) ∨
    Compatible i g E (replaceAt s j (s j ^^^ (s j &&& (1 <<< r)))) := by
  have same (v k : ℕ) (hk : enabled g k = true) (ne : k ≠ j) :
      ∃ t, Realizes E k (tagOf i k) t ∧ (replaceAt s j v k).testBit t = true := by
    simpa [replaceAt,ne] using ok k hk
  by_cases existsR : enabled g j = true ∧ Realizes E j (tagOf i j) r
  · left
    intro k hk
    by_cases e : k = j
    · subst k
      exact ⟨r,existsR.2,by simp [replaceAt,Nat.shiftLeft_eq]⟩
    exact same _ _ hk e
  · right
    intro k hk
    by_cases e : k = j
    · subst k
      obtain ⟨t,v,live⟩ := ok j hk
      have d : r ≠ t := fun z => existsR ⟨hk,z.symm ▸ v⟩
      exact ⟨t,v,by simp [replaceAt,Nat.testBit_xor,Nat.shiftLeft_eq,
        Nat.testBit_and,live,d]⟩
    exact same _ _ hk e

end
