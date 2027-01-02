import LeapsInBounds.Proofs.ZLoad
import LeapsInBounds.Proofs.ZTrack
import LeapsInBounds.Proofs.ZLevel

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Thirteen
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}
variable {p : I → F} {R : F}
variable {φ : ℕ → I} {L J : List ℕ}

def excludesPoint (L : List ℕ) (a : ℕ) : ℕ :=
  if (weight a ≤ 6 ∧ 2 ≤ covered L a) ∨ (weight a ≤ 8 ∧ 3 ≤ covered L a)
  then 32768 * zone 13 a else 0

theorem zone_bit {z : ℕ} (hz : z < 8192) (a : ℕ) :
    (32768 * zone 13 a).testBit (16*z+15) = true → z &&& a = z := by
  rw [zone_test,plane_times]
  intro t
  have e := (table_high (n:=8192) (f:=fun i => 32768*(if i &&& a = i then 1 else 0))
    (by intros;split <;> decide) hz).mp t
  split at e <;> omega

theorem level_bit {z k : ℕ} (hz : z < 8192) (hit : weight z = k) :
    (32768 * level 13 k).testBit (16*z+15) = true := by
  rw [level_eq,plane_times]
  apply (table_high _ hz).mpr
  · unfold weight at hit
    simp [lane,hit]
  · intros
    unfold lane
    split <;> decide

theorem inc_new (d : C ⊆ D) (hx : x ∈ D) (out : x ∉ C) (sub : p x ⊆ A) :
    (inside p C A).card + 1 ≤ (inside p D A).card := by
  have f : x ∉ inside p C A := fun h => out (mem_filter.mp h).1
  rw [←card_insert_of_notMem f]
  apply card_le_card
  apply insert_subset (mem_filter.mpr ⟨hx,sub⟩)
  intro i hi
  obtain ⟨a,b⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨d a,b⟩

theorem excludes_false (g : Panel p D P) (d : C ⊆ D) (h : Matches P φ)
    (r : Tracks p C φ L) (sz : narrow L = true) (hx : x ∈ D) (out : x ∉ C)
    {z : ℕ} (hz : z < 8192) (e : p x = board φ z) (a : ℕ)
    (bad : (excludesPoint L a).testBit (16*z+15) = true) : False := by
  unfold excludesPoint at bad
  split at bad
  next h1 =>
    have f := zone_bit hz a bad
    have u := inc_new d hx out (p:=p) (A:=board φ a)
      (by rw [e];exact (board_sub h g.width hz a).mpr f)
    rw [r.in_count h g.width sz] at u
    have len := board_size h g.width a
    rcases h1 with ⟨b,c⟩|⟨b,c⟩
    · have := g.three (h.sub a) (by omega)
      omega
    · have := g.tight _ (h.sub a) (by omega)
      omega
  next => simp at bad

def collectBits (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a::L => f a ||| collectBits f L

theorem one_bit {z : ℕ} {f : ℕ → ℕ} (h : (collectBits f L).testBit z = true) :
    ∃ a, (f a).testBit z = true := by
  induction L with
  | nil => simp [collectBits] at h
  | cons a t ih =>
    rw [collectBits,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (fun e => ⟨a,e⟩) ih

end Thirteen

end LeapsInBounds.Proofs.EdgeNeighborhood
