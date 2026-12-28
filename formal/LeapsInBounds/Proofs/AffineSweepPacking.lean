module

public import LeapsInBounds.Statements.LineArrangement
import all LeapsInBounds.Proofs.AffineLineSweep
import all LeapsInBounds.Proofs.AffineSweepSlots
import all LeapsInBounds.Proofs.AffineSweepStart
import Mathlib.Tactic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Counting relabellings with a fixed first coordinate

Permuting the second labels does not affect our ability to recover the
arrangement. Each arrangement therefore has many encodings.
Manas Agarwal with OpenAI Codex.
-/

noncomputable section
namespace LeapsInBounds.Proofs.SweepSlots
open Finset LeapsInBounds.LineArrangement LeapsInBounds.Proofs.AffineLineSweep

set_option maxHeartbeats 1200000

variable {n m : ℕ} {g h : Graphs n}

/-- The partner of i can be permuted arbitrarily among all labels larger than i. -/
abbrev Moves (n : ℕ) := (i : Fin n) → Equiv.Perm (↥(Ioi i : Finset (Fin n)))

def pairEquiv (n : ℕ) :
    Pair n ≃ Σ i : Fin n, ↥(Ioi i : Finset (Fin n)) where
  toFun p := ⟨p.val.1,p.val.2,mem_Ioi.mpr p.property⟩
  invFun s := ⟨(s.1,s.2.val),mem_Ioi.mp s.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def reshuffle (w : Moves n) : Equiv.Perm (Pair n) :=
  (pairEquiv n).trans ((Equiv.sigmaCongrRight w).trans (pairEquiv n).symm)

theorem reshuffle_first (w : Moves n) (p : Pair n) :
    (reshuffle w p).val.1 = p.val.1 := rfl

theorem reshuffle_inj : Function.Injective (reshuffle (n := n)) := by
  intro u v eq
  funext i
  apply Equiv.ext
  intro j
  apply Subtype.ext
  exact congrArg (fun p : Pair n => p.val.2)
    (congrArg (fun f : Equiv.Perm (Pair n) => f ((pairEquiv n).symm ⟨i,j⟩)) eq)

theorem moves_card (n : ℕ) :
    Fintype.card (Moves n) = ∏ i : Fin n, Nat.factorial (n-1-i.val) := by
  unfold Moves
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_perm,Fintype.card_coe,Fin.card_Ioi]

/-- The first slot necessarily starts a rank. -/
def flags (g : Graphs n) (m : ℕ) (i : Fin (m-1)) : Bool := mark g (i.val+1)

theorem flags_recover (e : Fin m ≃ Pair n) (hf : flags g m = flags h m) (i : Fin m) :
    mark g i.val = mark h i.val := by
  by_cases h0 : i.val = 0
  · have hit (G : Graphs n) : mark G i.val = true := by
      apply (marked _ _).mpr
      exact ⟨listing e G i,le_antisymm (below e G i) (by rw [h0];omega)⟩
    rw [hit,hit]
  · let j : Fin (m-1) := ⟨i.val-1,by omega⟩
    have hj : i.val = j.val+1 := by dsimp [j]; omega
    rw [hj]
    exact congrFun hf j

def packed (e : Fin m ≃ Pair n) (g : Graphs n) (w : Moves n) :
    Equiv.Perm (Fin m) × (Fin (m-1) → Bool) × Bool :=
  ((listing e g).trans ((reshuffle w).trans e.symm), flags g m, dummy g)

theorem unpack (e : Fin m ≃ Pair n) {u v : Moves n} (hg : ready g)
    (hh : ready h) (he : packed e g u = packed e h v) :
    code e g = code e h := by
  classical
  have first := congrArg Prod.fst he
  have bits := congrArg (fun t => t.2.1) he
  have last : dummy g = dummy h := congrArg (fun t => t.2.2) he
  have markedEq := flags_recover (g := g) (h := h) e bits
  funext i
  have ha : (listing e g i).val.1 = (listing e h i).val.1 := by
    have hq : reshuffle u (listing e g i) = reshuffle v (listing e h i) :=
      e.symm.injective (DFunLike.congr_fun first i)
    rw [← reshuffle_first u, ← reshuffle_first v (listing e h i),hq]
  have fin : g.finite (listing e g i) ↔ h.finite (listing e h i) := by
    have h0 : (¬g.finite (listing e g i)) ↔ ¬h.finite (listing e h i) := by
      have eq : rank g.root (listing e g i) = rank h.root (listing e h i) :=
        le_antisymm (recover e g h markedEq i) (recover e h g (fun j => (markedEq j).symm) i)
      rw [is_dummy g hg,is_dummy h hh,eq,last]
    exact not_iff_not.mp h0
  simp only [code,letter,fin,ha,markedEq]

theorem different (e : Fin m ≃ Pair n) (g : Graphs n) :
    Function.Injective (packed e g) := by
  intro u v he
  have first := congrArg Prod.fst he
  apply reshuffle_inj
  ext p : 1
  obtain ⟨i,rfl⟩ := (listing e g).surjective p
  exact e.symm.injective (DFunLike.congr_fun first i)

end LeapsInBounds.Proofs.SweepSlots
