import LeapsInBounds.Proofs.Fringe.Common
import LeapsInBounds.Proofs.Fringe.Lines

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


abbrev IdxSet := Finset Ix
def tall (M : Grid) := univ.filter fun i => 7 ≤ wt M i
def labels (M : Grid) (i : Ix) := adj M i ∩ tall (flipBoard M)
def misses (M : Grid) (i : Ix) :=
  univ.filter fun j => j ≠ i ∧ (adj M i ∩ adj M j).card = 0
def near (M : Grid) (i : Ix) := insert i (misses M i)
def complete (M : Grid) : Prop := ∀ i ∈ tall M, misses M i = ∅
def partitionAt (M : Grid) (i : Ix) : Prop :=
  ∀ j ∈ tall (flipBoard M), ((near M i).filter (fun y => j ∈ labels M y)).card = 1

variable {M : Grid} {i j x y : Ix}

@[simp] theorem tall_iff : i ∈ tall M ↔ 7 ≤ wt M i := by simp [tall]

theorem labels_iff : j ∈ labels M i ↔ j ∈ adj M i ∧ j ∈ tall (flipBoard M) :=
  mem_inter

theorem label_high {M : Grid} {i} : labels M i ⊆ tall (flipBoard M) := inter_subset_right
theorem label_adj {M : Grid} {i} : labels M i ⊆ adj M i := inter_subset_left

theorem tall_pop (M : Grid) : ((tall M).card : ℤ) = pop M := by
  simp [pop,heavy,hi,tall]

theorem labels_hit (M : Grid) (i : Ix) : ((labels M i).card : ℤ) = hit M i := by
  have e : labels M i = (adj M i).filter (fun j => 7 ≤ wt (flipBoard M) j) := by
    ext y
    simp [labels]
  rw [e,hit,load]
  simp [heavy,hi]

theorem adj_wt (M : Grid) (i : Ix) : ((adj M i).card : ℤ) = wt M i := rfl

theorem flip_mem : i ∈ adj (flipBoard M) j ↔ j ∈ adj M i := by
  rw [mem_adj,mem_adj]
  rfl

theorem miss_iff : j ∈ misses M i ↔ j ≠ i ∧ (adj M i ∩ adj M j).card = 0 := by
  simp [misses]

theorem miss_comm : j ∈ misses M i ↔ i ∈ misses M j := by
  rw [miss_iff,miss_iff,inter_comm,ne_comm]

@[simp] theorem no_self (M : Grid) (i : Ix) : i ∉ misses M i := by simp [miss_iff]

theorem near_iff : j ∈ near M i ↔ j = i ∨ j ∈ misses M i := mem_insert
@[simp] theorem self_near (M : Grid) (i : Ix) : i ∈ near M i := mem_insert_self _ _
theorem near_comm : j ∈ near M i ↔ i ∈ near M j := by rw [near_iff,near_iff,miss_comm,eq_comm]
theorem near_of_miss (h : j ∈ misses M i) : j ∈ near M i := near_iff.mpr (.inr h)
theorem near_size (M : Grid) (i : Ix) : (near M i).card = (misses M i).card + 1 :=
  card_insert_of_notMem (no_self M i)

theorem hit_le_one (H : Candidate M) (e : i ≠ j) : (adj M i ∩ adj M j).card ≤ 1 := by
  have eq : adj M i ∩ adj M j = (adj M i).filter fun t => M j t = true := by
    ext t; simp [mem_adj]
  rw [eq]
  exact common H e

theorem labels_le_one (H : Candidate M) (e : i ≠ j) : (labels M i ∩ labels M j).card ≤ 1 :=
  (card_le_card (inter_subset_inter label_adj label_adj)).trans (hit_le_one H e)

theorem count_cross (M : Grid) (A B : IdxSet) :
    ∑ i ∈ A, (adj M i ∩ B).card =
      ∑ j ∈ B, (adj (flipBoard M) j ∩ A).card := by
  rw [incidence]
  apply sum_congr rfl
  intro j _
  congr 1
  ext i
  simp only [mem_filter,mem_inter,flip_mem,and_comm]

theorem num_meet (H : Candidate M) (i : Ix) (A : IdxSet) (hi : i ∉ A) :
    (∑ x ∈ A, (adj M x ∩ adj M i).card) + (A ∩ misses M i).card = A.card := by
  have eq : A ∩ misses M i = A.filter (· ∈ misses M i) := by ext; simp
  rw [eq,card_filter,← sum_add_distrib]
  have f (x : Ix) (hx : x ∈ A) :
      (adj M x ∩ adj M i).card + (if x ∈ misses M i then 1 else 0) = 1 := by
    have ne : x ≠ i := by exact fun ex => hi (ex ▸ hx)
    have e := hit_le_one H ne
    by_cases p : x ∈ misses M i
    · have z := (miss_iff.mp p).2
      rw [ite_eq_left p,inter_comm,z]
    · have z : (adj M x ∩ adj M i).card ≠ 0 := fun q =>
        p (miss_iff.mpr ⟨ne,by rw [inter_comm,q]⟩)
      rw [ite_eq_right p]
      omega
  rw [sum_congr rfl f,sum_const,smul_eq_mul,mul_one]

theorem miss_balance (H : Candidate M) (absent : j ∉ adj M i) :
    (misses M i ∩ adj (flipBoard M) j).card + (adj M i).card =
    (misses (flipBoard M) j ∩ adj M i).card + (adj (flipBoard M) j).card := by
  have a := num_meet H i (adj (flipBoard M) j) (fun z => absent (flip_mem.mp z))
  have b := num_meet (reverse H) j (adj M i) absent
  rw [count_cross,inter_comm _ (misses M i)] at a
  rw [inter_comm _ (misses (flipBoard M) j)] at b
  omega

theorem all_meet (H : Candidate M) (i : Ix) :
    ((misses M i).card : ℤ) + (∑ j ∈ adj M i, (wt (flipBoard M) j - 1)) = 37 := by
  have a := num_meet H i (univ.erase i) (by simp)
  have eq : univ.erase i ∩ misses M i = misses M i :=
    inter_eq_right.mpr (fun x hx => mem_erase.mpr ⟨(miss_iff.mp hx).1,mem_univ _⟩)
  rw [eq,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at a
  have b := count_cross M univ (adj M i)
  simp only [inter_univ] at b
  have u := add_sum_erase univ (fun x => (adj M x ∩ adj M i).card) (mem_univ i)
  rw [inter_self,b] at u
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  simp only [wt,deg,←Nat.cast_sum]
  rw [← u,Nat.cast_add,add_sub_cancel_left,add_comm,← Nat.cast_add,a]
  norm_num
