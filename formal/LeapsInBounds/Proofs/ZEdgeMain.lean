module

public import LeapsInBounds.Proofs.ZEdgeLocal

@[expose] public section
namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000


private theorem swap (M : Large) (f : I → ℤ) :
    (∑ i, ∑ j ∈ adj M i, f j) = ∑ j, (deg (flipBoard M) j:ℤ)*f j := by
  simp only [adj,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  rfl

private theorem balance (e : ℕ) : (e:ℤ)*a e = 14*((e:ℤ)-13) + 2*low e + bonus e := by
  unfold bonus a
  ring

theorem accounting (M : Large) :
    (∑ i, S M i) = 14*((ones M:ℤ)-234) + 2*small (flipBoard M) + reserve (flipBoard M) := by
  unfold S small reserve
  rw [swap]
  simp only [balance,sum_add_distrib,← mul_sum, sum_sub_distrib, degrees,count_flip]
  simp

theorem local_claim (M : Large)
    (z11 : UpperBound 11 4 86) (z12 : UpperBound 12 4 100) (z17 : UpperBound 17 5 213)
    (cl : clear M 5 univ univ) (big : 237 ≤ ones M) (i : I) :
    S M i ≤ 3+2*low (deg M i) ∧
      (reserve (flipBoard M) ≤ 12 → S M i ≤ 2+2*low (deg M i)) := by
  have hi := min_degree z17 M cl big i
  have hj := min_degree z17 (flipBoard M) (clear_flip cl) (by rwa [count_flip])
  have mx : deg M i ≤ 18 := (card_le_univ (adj M i)).trans (by simp)
  exact numerical _ _ _ _ hi mx (x_bound M i) (charge M i)
    (local_bound z11 z12 cl i hi hj _)

private theorem collect (M : Large) (k : ℤ) (h : ∀ i, S M i ≤ k+2*low (deg M i)) :
    14*((ones M:ℤ)-234) + 2*small (flipBoard M) + reserve (flipBoard M) ≤
      18*k + 2*small M := by
  have z := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [accounting,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at z
  simpa only [small, card_univ, I, Fintype.card_fin, Nat.cast_ofNat] using z

private theorem contradiction_side (M : Large)
    (z11 : UpperBound 11 4 86) (z12 : UpperBound 12 4 100) (z17 : UpperBound 17 5 213)
    (cl : clear M 5 univ univ) (big : 237 ≤ ones M) (side : small M ≤ small (flipBoard M)) :
    False := by
  have row := local_claim M z11 z12 z17 cl big
  have weak := collect M 3 (fun i => (row i).1)
  have r : reserve (flipBoard M) ≤ 12 := by omega
  have strong := collect M 2 (fun i => (row i).2 r)
  have nonneg := reserve_nonneg (flipBoard M)
  omega

/-- Count four-cycles through an edge by deleting its endpoints.
The three hypotheses are smaller values recorded in Leaps in Bounds. -/
theorem upper_18_5_of_smaller
    (z11 : UpperBound 11 4 86) (z12 : UpperBound 12 4 100) (z17 : UpperBound 17 5 213) :
    UpperBound 18 5 236 := by
  intro M h
  by_contra! bad
  have big : 237 ≤ ones M := by omega
  have cl := free_clear h
  rcases le_total (small M) (small (flipBoard M)) with h1 | h1
  · exact contradiction_side M z11 z12 z17 cl big h1
  · exact contradiction_side (flipBoard M) z11 z12 z17 (clear_flip cl) (by rwa [count_flip]) h1

#print axioms upper_18_5_of_smaller

end LeapsInBounds.Proofs.EdgeNeighborhood
