import LeapsInBounds.Proofs.ZBlankHoles

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

namespace Missing
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}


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

theorem heavy_number (hi : deg M i = 12) (h : ∀ j, 12 ≤ deg (flipBoard M) j)
    (e : S M i = 4) (ex : ∀ x ∈ rest i, common M i x = 8 ∨ common M i x = 9) :
    (heavy M i).card = 12 := by
  have t : ∀ x ∈ rest i, common M i x =
      8 + (if common M i x = 9 then 1 else 0) := by
    intro x hx
    rcases ex x hx with f|f <;> rw [f] <;> decide
  have q := sum_congr (s₁:=rest i) rfl t
  rw [common_total hi h,e,sum_add_distrib,sum_const,rest_card,nsmul_eq_mul,Finset.sum_boole] at q
  unfold heavy
  omega

theorem corner_twelve (cl : clear M 5 univ univ) (hi : deg M i = 12)
    (h : ∀ j, 12 ≤ deg (flipBoard M) j) (hj : j ∈ adj M i) :
    corners M i j ≤ 7*((deg (flipBoard M) j:ℤ)-1)+9 := by
  have e := h j
  have v := corner_bound eleven twelve cl i j hj hi.ge e
  rw [hi] at v
  unfold allowance at v
  rw [Nat.cast_sub (show 1 ≤ deg (flipBoard M) j by omega), ite_eq_left (Or.inl rfl)] at v
  norm_num at v
  omega

theorem tight_column (cl : clear M 5 univ univ) (hi : deg M i = 12)
    (h : ∀ j, 12 ≤ deg (flipBoard M) j)
    (e : S M i = 4) (tight : ∑ j ∈ adj M i, corners M i j = 1144)
    (hj : j ∈ adj M i) : corners M i j = 7*((deg (flipBoard M) j:ℤ)-1)+9 := by
  apply (sum_eq_sum_iff_of_le (s:=adj M i) (fun j hj => corner_twelve cl hi h hj)).mp _ j hj
  rw [tight,sum_add_distrib,←mul_sum,←common_sum M i h,common_total hi h,e,
    sum_const,nsmul_eq_mul,← show deg M i = (adj M i).card from rfl,hi]
  norm_num

theorem distribute (M : Large) (i j : I)
    (ex : ∀ x ∈ rest i, common M i x = 8 ∨ common M i x = 9)
    (hj : j ∈ adj M i) :
    corners M i j = 7*((via M i j).card:ℤ)+(heavy M i).card-
      (pen (holes M i) (heavy M i) j).card := by
  have f : pen (holes M i) (heavy M i) j =
      (rest i).filter fun x => common M i x = 9 ∧ M x j ≠ true := by
    ext x
    simp only [mem_pen,holes,mem_sdiff,hj,true_and,mem_heavy,mem_filter,and_assoc,
      show ∀ x, (j ∈ adj M x) = (M x j = true) from fun x => propext mem_adj]
  rw [corner_row M i j hj,f,heavy,via,Finset.card_filter,Finset.card_filter,Finset.card_filter]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum,←sum_add_distrib,
    ←sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  rcases ex x hx with g|g <;> rw [g] <;> cases M x j <;> decide

theorem regular (cl : clear M 5 univ univ) (hi : deg M i = 12)
    (h : ∀ j, 12 ≤ deg (flipBoard M) j)
    (e : S M i = 4) (tight : ∑ j ∈ adj M i, corners M i j = 1144)
    (hj : j ∈ adj M i) : (pen (holes M i) (heavy M i) j).card = 3 := by
  have ex : ∀ x ∈ rest i, common M i x = 8 ∨ common M i x = 9 :=
    fun _ hx => common_tight hi h e tight hx
  have q := distribute M i j ex hj
  rw [tight_column cl hi h e tight hj,via_card M i j hj,heavy_number hi h e ex] at q
  have := h j
  omega

end Missing

end LeapsInBounds.Proofs.EdgeNeighborhood
