import LeapsInBounds.Proofs.ZTrimPrice

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

theorem at_least_eleven (cl : clear M 5 univ univ) (big : 236 ≤ ones M) (i : I) :
    11 ≤ deg M i := by
  have cap : Cap 5 17 18 225 :=
    cap_flip (grow (r:=17) (square_cap seventeen) (by decide) (by decide))
  have q := cap M (univ.erase i) univ (by simp) (by simp) (clear_smaller cl (erase_subset _ _) (Subset.refl _))
  rw [row_erase _ _ _ _ (mem_univ _),← count_mass, Finset.sum_boole] at q
  change (ones M:ℤ) - (deg M i:ℤ) ≤ (225:ℤ) at q
  omega

theorem next_min (cl : clear M 5 univ univ) (big : 236 ≤ ones M) (z : I) :
    12 ≤ deg M z := by
  by_contra! small
  let N : Large := fun x y => if x = z then false else M x y
  have zero : ∀ j, N z j = false := by simp [N]
  have nc : clear N 5 univ univ := by
    intro X hx Y hy cx cy ok
    refine cl X hx Y hy cx cy ?_
    intro x h y k
    have u := ok x h y k
    by_cases e : x = z
    · simp [N,e] at u
    simpa [N,e] using u
  have e : ∀ D : F, mass N (rest z) D = mass N univ D := by
    intro D
    rw [rest,row_erase _ _ _ _ (mem_univ z)]
    simp [zero]
  have same : mass N (rest z) univ = mass M (rest z) univ := by
    unfold mass
    refine sum_congr rfl ?_
    intro i h
    simp [N,(mem_erase.mp h).1]
  have many : 225 ≤ ones N := by
    rw [e,← count_mass,rest,row_erase _ _ _ _ (mem_univ _),
      ← count_mass,Finset.sum_boole] at same
    change (ones N:ℤ) = (ones M:ℤ) - (deg M z:ℤ) at same
    omega
  have col : ∀ j, 12 ≤ deg (flipBoard N) j := by
    intro j
    have w := square_cap seventeen N (rest z) (rest j) (rest_card z) (rest_card j)
      (clear_smaller nc (subset_univ _) (subset_univ _))
    rw [e,←mass_flip,rest,row_erase _ _ _ _ (mem_univ j),← count_mass,count_flip,
      Finset.sum_boole] at w
    change (ones N:ℤ) - (deg (flipBoard N) j:ℤ) ≤ (213:ℤ) at w
    omega
  refine trimmed_contra nc zero ?_ col many
  intro i h
  have f : adj N i = adj M i := by
    ext j
    simp [mem_adj,N,(mem_erase.mp h).1]
  unfold deg
  rw [f]
  exact at_least_eleven cl big i

end LeapsInBounds.Proofs.EdgeNeighborhood
