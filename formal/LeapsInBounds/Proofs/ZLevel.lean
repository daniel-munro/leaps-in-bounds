import LeapsInBounds.Proofs.ZPlane

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Thirteen
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}
variable {p : I → F} {R : F}

def level : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => level n k + ((if k = 0 then 0 else level n (k-1)) <<< (16*2^n))

def lane (n k i : ℕ) := if pop n i = k then 1 else 0

theorem level_eq (n k : ℕ) : level n k = plane n (lane n k) := by
  induction n generalizing k with
  | zero => rw [plane_single,level]; simp [lane,pop,eq_comm]
  | succ n ih =>
    rw [plane_cut,level,ih]
    congr 1
    · exact plane_eq _ (fun i hi => by rw [lane,lane,pop_low hi])
    · congr 1
      by_cases e : k = 0
      · rw [ite_eq_left e,← plane_nil n]
        apply plane_eq
        intro i hi
        simp [lane,pop_high hi,e]
      rw [ite_eq_right e,ih]
      apply plane_eq
      intro i hi
      rw [lane,lane,pop_high hi]
      split_ifs <;> omega

def fill : ℕ → ℕ
  | 0 => 1
  | n+1 => let v := fill n; v + (v <<< (16*2^n))

theorem fill_eq (n : ℕ) : fill n = plane n (fun _ => 1) := by
  induction n with
  | zero => rw [plane_single];rfl
  | succ n ih => rw [plane_cut,fill,ih]

def zone : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, a =>
    let v := zone n a
    v + ((if a.testBit n then v else 0) <<< (16*2^n))

def inward (n a i : ℕ) := if marks n i ⊆ marks n a then 1 else 0

theorem section_low (n a : ℕ) : marks (n+1) a ∩ range n = marks n a := by
  ext i
  simp only [mem_inter,mem_range,mark_iff]
  exact ⟨fun e => ⟨e.2,e.1.2⟩,fun e => ⟨⟨Nat.lt_succ_of_lt e.1,e.2⟩,e.1⟩⟩

theorem inside_next (n a i : ℕ) : marks n i ⊆ marks (n+1) a ↔ marks n i ⊆ marks n a := by
  rw [← section_low n a]
  exact ⟨fun h => subset_inter h (filter_subset _ _),fun h => h.trans inter_subset_left⟩

theorem zone_eq (n a : ℕ) : zone n a = plane n (inward n a) := by
  induction n with
  | zero => rw [plane_single,zone];simp [inward,marks]
  | succ n ih =>
    rw [zone,ih,plane_cut]
    dsimp only
    congr 1
    · apply plane_eq
      intro i hi
      simp only [inward,marks_low hi,inside_next]
    · congr 1
      split
      next h =>
        apply plane_eq
        intro i hi
        simp [inward,marks_high hi,insert_subset_iff,inside_next,h]
      next h =>
        rw [← plane_nil n]
        apply plane_eq
        intro i hi
        simp [inward,marks_high hi,insert_subset_iff,inside_next,h]

theorem zone_test (a : ℕ) : zone 13 a = plane 13 (fun i => if i &&& a = i then 1 else 0) := by
  rw [zone_eq]
  apply plane_eq
  intro z hz
  change (if cells z ⊆ cells a then 1 else 0) = _
  simp only [smaller hz]

end Thirteen

end LeapsInBounds.Proofs.EdgeNeighborhood
