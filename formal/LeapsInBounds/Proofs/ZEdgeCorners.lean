module

public import LeapsInBounds.Proofs.ZEdgeRect

@[expose] public section
namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000


def rest (i : I) : F := univ.erase i
def via (M : Large) (i j : I) : F := (rest i).filter fun x => M x j = true
def common (M : Large) (i x : I) : ℤ :=
  ∑ j ∈ adj M i, if M x j = true then 1 else 0
def corners (M : Large) (i j : I) : ℤ :=
  mass M (via M i j) ((adj M i).erase j)

theorem rest_card (i : I) : (rest i).card = 17 := by simp [rest]

theorem via_card (M : Large) (i j : I) (hj : j ∈ adj M i) :
    (via M i j).card = deg (flipBoard M) j - 1 := by
  have h : via M i j = (adj (flipBoard M) j).erase i := by
    ext x
    simp [via,rest,mem_adj,flipBoard]
  rw [h,card_erase_of_mem]
  · rfl
  · simpa [mem_adj,flipBoard] using hj

theorem corner_clear {M : Large} {i j : I} (cl : clear M 5 univ univ) (hj : j ∈ adj M i) :
    clear M 4 (via M i j) ((adj M i).erase j) := by
  intro X hx Y hy cx cy ok
  have mem (x) (h : x ∈ X) : x ≠ i ∧ M x j = true := by
    simpa [via,rest] using hx h
  have mem' (y) (h : y ∈ Y) : y ≠ j ∧ M i y = true := by
    simpa [mem_adj] using hy h
  have nx : i ∉ X := fun h => (mem i h).1 rfl
  have ny : j ∉ Y := fun h => (mem' j h).1 rfl
  apply cl (insert i X) (subset_univ _) (insert j Y) (subset_univ _)
    (by rw [card_insert_of_notMem nx,cx]) (by rw [card_insert_of_notMem ny,cy])
  intro x he y hf
  rcases mem_insert.mp he with rfl | h
  · rcases mem_insert.mp hf with rfl | h'
    · exact mem_adj.mp hj
    · exact (mem' y h').2
  · rcases mem_insert.mp hf with rfl | h'
    · exact (mem x h).2
    · exact ok x h y h'

theorem corner_bound {M : Large} (z11 : UpperBound 11 4 86) (z12 : UpperBound 12 4 100)
    (cl : clear M 5 univ univ) (i j : I) (hj : j ∈ adj M i)
    (hi : 12 ≤ deg M i) (he : 12 ≤ deg (flipBoard M) j) :
    corners M i j ≤ allowance (deg M i - 1) (deg (flipBoard M) j - 1) := by
  have h : Cap 4 (deg (flipBoard M) j - 1) (deg M i - 1)
      (allowance (deg M i - 1) (deg (flipBoard M) j - 1)) :=
    cap_flip (rect z11 z12 _ _ (by omega) (by omega))
  exact h M _ _ (via_card M i j hj) (card_erase_of_mem hj) (corner_clear cl hj)

theorem common_sum (M : Large) (i : I) (h : ∀ j, 12 ≤ deg (flipBoard M) j) :
    (∑ x ∈ rest i, common M i x) =
    ∑ j ∈ adj M i, ((deg (flipBoard M) j:ℤ)-1) := by
  unfold common
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [Finset.sum_boole]
  change ((via M i j).card:ℤ) = _
  rw [via_card M i j hj, Nat.cast_sub (by have := h j; omega), Nat.cast_one]

private theorem corner_row (M : Large) (i j : I) (hj : j ∈ adj M i) :
    corners M i j =
    ∑ x ∈ rest i, (if M x j = true then 1 else 0) * (common M i x - 1) := by
  unfold corners mass via
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : M x j = true
  · rw [ite_eq_left h,ite_eq_left h,one_mul]
    have e := sum_erase_add (adj M i) (fun y => if M x y = true then (1:ℤ) else 0) hj
    rw [ite_eq_left h] at e
    exact eq_sub_of_add_eq e
  · simp [h]

theorem sum_corners (M : Large) (i : I) :
    (∑ j ∈ adj M i, corners M i j) =
    ∑ x ∈ rest i, common M i x * (common M i x - 1) := by
  rw [sum_congr rfl (fun j hj => corner_row M i j hj),sum_comm]
  exact sum_congr rfl fun x _ => (sum_mul _ _ _).symm

private theorem convex (k t : ℤ) :
    2*t*k-t*(t+1) ≤ k*(k-1) := by
  by_cases h : k ≤ t
  · nlinarith [mul_nonneg (show 0 ≤ t-k by omega) (show 0 ≤ t+1-k by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ k-t by omega) (show 0 ≤ k-t-1 by omega)]

theorem corner_lower (M : Large) (i : I) (t : ℤ) :
    2*t*(∑ x ∈ rest i, common M i x) - 17*(t*(t+1)) ≤
    ∑ j ∈ adj M i, corners M i j := by
  rw [sum_corners]
  have q := sum_le_sum (s:=rest i) (fun x _ => convex (common M i x) t)
  rw [sum_sub_distrib,← mul_sum,sum_const, rest_card,nsmul_eq_mul] at q
  exact q

end LeapsInBounds.Proofs.EdgeNeighborhood
