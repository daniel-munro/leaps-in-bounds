import LeapsInBounds.Proofs.ZBlankReg

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}


open Missing

theorem twelve_limit (cl : clear M 5 univ univ) (hi : deg M i = 12)
    (h : ∀ j, 12 ≤ deg (flipBoard M) j) : S M i ≤ 3 := by
  by_contra! bad
  have v := local_cap eleven twelve cl i hi.ge h
  rw [hi] at v
  norm_num [top] at v
  have q := corner_lower M i 8
  rw [common_total hi h] at q
  have e : S M i = 4 := by omega
  have eq : ∑ j ∈ adj M i, corners M i j = 1144 := by omega
  have ex : ∀ x ∈ rest i, common M i x = 8 ∨ common M i x = 9 :=
    fun _ hx => common_tight hi h e eq hx
  have g : Grid (holes M i) (rest i) (adj M i) (heavy M i) := by
    refine ⟨hi,heavy_number hi h e ex,filter_subset _ _,fun x _ => inside_hole M i x,
      ?_,?_,fun _ hj => regular cl hi h e eq hj,?_⟩
    · intro x hx
      have t := hole_count M i x
      rw [(mem_heavy.mp hx).2,hi] at t
      omega
    · intro x hx xl
      have t := hole_count M i x
      have := (ex x hx).resolve_right fun e => xl (mem_heavy.mpr ⟨hx,e⟩)
      omega
    · intro x hx y hy z hz w hw
      exact holes_cover cl hi hx hy hz hw
  exact g.impossible (rest_card _)

theorem sum_le_three (cl : clear M 5 univ univ) (big : 236 ≤ ones M) (i : I) : S M i ≤ 3 := by
  have h := next_min (clear_flip cl) (by rwa [count_flip])
  have hi := next_min cl big i
  by_cases e : deg M i = 12
  · exact twelve_limit cl e h
  have t := numerical _ _ _ _ hi ((card_le_univ (adj M i)).trans (by simp))
    (x_bound M i) (charge M i) (local_bound eleven twelve cl i hi h _)
  simpa [low,e] using t.1

theorem low_le_small (M : Large) (i : I) : X M i ≤ small (flipBoard M) := by
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => by
    unfold low;split <;> omega)

theorem budget_three (cl : clear M 5 univ univ) (big : 236 ≤ ones M) :
    2*small (flipBoard M)+reserve (flipBoard M) ≤ 26 := by
  have v := sum_le_sum (s:=univ) (fun i _ => sum_le_three cl big i)
  rw [accounting,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at v
  omega

theorem witness_three (d : ℕ) (s x r : ℤ) (hd : 13 ≤ d) (hd' : d ≤ 18)
    (hx : x ≤ d) (hr : 4*s+10*x-6*(d:ℤ) ≤ r)
    (h : 2*tan d*((d:ℤ)*12+s)-17*(tan d*(tan d+1)) ≤ top d s x)
    (hs : 2*x+r ≤ 26) : s ≤ 2 := by
  interval_cases d <;> norm_num [low,tan,top] at * <;> omega

theorem sum_limit (cl : clear M 5 univ univ) (big : 236 ≤ ones M) (i : I) :
    S M i ≤ 2 + low (deg M i) := by
  have hi := next_min cl big i
  by_cases e : deg M i = 12
  · simpa [low,e] using sum_le_three cl big i
  have hj := next_min (clear_flip cl) (by rwa [count_flip])
  have t := witness_three _ _ _ _ (show 13 ≤ deg M i by omega)
    ((card_le_univ (adj M i)).trans (by simp)) (x_bound M i) (charge M i)
    (local_bound eleven twelve cl i hi hj _) (by
      have := budget_three cl big
      have := low_le_small M i
      omega)
  simpa [low,e] using t

theorem lean_side (cl : clear M 5 univ univ) (big : 236 ≤ ones M) :
    2*small (flipBoard M)+reserve (flipBoard M) ≤ 8+small M := by
  have v := sum_le_sum (s:=univ) (fun i _ => sum_limit cl big i)
  rw [accounting,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at v
  change _ ≤ (18:ℤ) * 2 + small M at v
  omega

end LeapsInBounds.Proofs.EdgeNeighborhood
