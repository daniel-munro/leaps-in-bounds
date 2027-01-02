import LeapsInBounds.Proofs.Rim.Twelve

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Rim37
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


/-- Two-load rows of degree six. -/
def Duo (M : Grid) (i : Ix) : Prop := wt M i = 6 ∧ hit M i = 2
def duoRows (M : Grid) := univ.filter (fun i => wt M i = 6 ∧ hit M i = 2)

def mark (M : Grid) (i : Ix) : ℤ := if wt M i = 6 ∧ hit M i = 2 then 1 else 0

variable {M : Grid} {i j z : Ix}

theorem duo_mem : i ∈ duoRows M ↔ Duo M i := by simp [duoRows,Duo]

theorem mark_pos (u : Duo M i) : mark M i = 1 := ite_eq_left u

theorem mark_nn (M : Grid) (i : Ix) : 0 ≤ mark M i := by unfold mark;split <;> decide

namespace CaseB
variable (B : CaseB M)
include B

theorem charge_duo (i : Ix) : mark M i + hit M i =
    3 - 2 * heavy M i + rebate M i + light M i * hit M i - 3 * light M i := by
  have v := B.left.rows i
  rcases v with p|p|p
  · simp [mark,heavy,hi,light,lo,rebate,p.1]
  · have h : hit M i = 2 ∨ hit M i = 3 := by omega
    rcases h with h|h <;> simp [mark,heavy,hi,light,lo,rebate,p.1,h]
  · have a := B.tall_hit (i := i) (tall_iff.mpr (by omega))
    simp [mark,heavy,hi,light,lo,rebate,p.1,a]

theorem duo_sum : ∑ i, mark M i = 2 * zsum M := by
  have q := sum_congr (s₁ := univ) rfl (fun i _ => B.charge_duo i)
  rw [sum_add_distrib,total_load B.right.top,B.right.count,sum_sub_distrib,sum_add_distrib,
    sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    ← mul_sum,← mul_sum,← pop,B.left.count,rebate_sum,← zsum,B.balance,B.light_sum] at q
  omega

theorem mark_small (w : wt M i = 6) : mark M i + hit M i = 3 := by
  have h := B.left.rows i
  unfold mark
  split <;> omega

theorem duo_z (w : wt M z = 5) :
    ∑ i ∈ misses M z, mark M i = 9 - hit M z + 3 * offset M z := by
  have p := sum_congr (s₁ := misses M z) rfl
    (fun i h => B.mark_small (B.zmiss_six w h))
  rw [sum_add_distrib,B.weight_on_misses,w,sum_const,nsmul_eq_mul] at p
  have s := B.misses_eq z
  omega

theorem z_types (w : wt M z = 5) :
    (hit M z = 3 ∧ offset M z = 0 ∧ (misses M z).card = 8) ∨
    (hit M z = 4 ∧ offset M z = 1 ∧ (misses M z).card = 8) := by
  have u := sum_le_sum_of_subset_of_nonneg (f := mark M) (subset_univ (misses M z))
    (fun i _ _ => mark_nn M i)
  rw [B.duo_z w,B.duo_sum,B.z_load w] at u
  have a := B.misses_eq z
  have b := B.left.rows z
  have c := B.z_bound w
  have d := B.offset_range z
  omega

theorem seesZ (w : wt M z = 5) (u : Duo M i) : i ∈ misses M z := by
  by_contra no
  have t := sum_le_sum_of_subset_of_nonneg (f := mark M)
    (subset_univ (insert i (misses M z))) (fun j _ _ => mark_nn M j)
  rw [sum_insert no,mark_pos u,B.duo_z w,B.duo_sum,B.z_load w] at t
  have e := B.z_types w
  omega

theorem duo_data (u : Duo M i) : offset M i = 0 ∧ (near M i).card = 5 := by
  obtain ⟨z,w⟩ := B.existsZ
  have v := miss_comm.mp (B.seesZ w u)
  have t := single_le_sum (f := fun j => hit M j - 2)
    (fun j h => sub_nonneg.mpr (B.min_near u.1 j h)) (near_of_miss v)
  rw [sum_sub_distrib,near_load B.good u.1,B.right.count,sum_const,nsmul_eq_mul] at t
  have a := B.misses_eq i
  have b := B.offset_range i
  have c := B.z_types w
  rw [near_size] at t ⊢
  have h := u.1
  have x := u.2
  omega

theorem nonduo_hit (w : wt M i = 6) (u : ¬ Duo M i) : hit M i = 3 := by
  have := B.left.rows i
  unfold Duo at u
  omega

theorem all_duos (w : wt M z = 5) (x : hit M z = 4) (e : i ∈ misses M z) :
    Duo M i := by
  refine ⟨B.zmiss_six w e,?_⟩
  refine all_equal 2 (f := hit M) (fun j h => ?_) ?_ _ e
  · have v := B.zmiss_six w h
    have l := B.left.rows j
    omega
  · rw [B.weight_on_misses,w,x]
    have := B.z_types w
    omega
