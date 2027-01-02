import LeapsInBounds.Proofs.ZSqLoads

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

variable {n e : ℕ} {M : Board n} {i k : Fin n}

theorem codegree (h : Dense e M) (i : Fin n) :
    ∑ j ∈ adj M i, ((deg (flipBoard M) j:ℤ)-1) ≤ (n:ℤ)-1 := by
  have c := charge h i (fun _ => 1) (fun _ => by decide)
  unfold load at c
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at c
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  unfold deg at *
  omega

theorem codegree_bill (h : Dense e M) (p : ℕ → ℕ) :
    edges M (fun i j => (p (deg M i):ℤ) * ((deg (flipBoard M) j:ℤ)-1)) ≤
      ∑ i, ((n:ℤ)-1) * p (deg M i) := by
  apply sum_le_sum
  intro i _
  rw [← mul_sum,mul_comm]
  exact mul_le_mul_of_nonneg_right (codegree h i) (Int.natCast_nonneg _)

theorem degree_pairs (h : Dense e M) :
    (∑ i, (deg M i:ℤ)*((deg M i:ℤ)-1)) ≤ (n:ℤ)*((n:ℤ)-1) := by
  have a := codegree_bill (reverse h) (fun _ => 1)
  simp only [Nat.cast_one,one_mul,mul_one,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at a
  rw [last] at a
  exact a

def slip (d : ℕ) : ℤ := ((d:ℤ)-6)*((d:ℤ)-7)

theorem slip_ok (d : ℕ) : 0 ≤ slip d := by
  unfold slip
  by_cases hd : d ≤ 6
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem slip_sum (h : Dense e M) :
    ∑ i, slip (deg M i) ≤ (n:ℤ)*(n+41)-12*e := by
  have w (d : ℕ) : slip d = (d:ℤ)*((d:ℤ)-1) - 12*d + 42 := by unfold slip;ring
  simp only [w,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,degrees]
  linarith [h.large,degree_pairs h]

theorem load_sum (M : Board n) (w : Fin n → ℤ) :
    ∑ i, load M w i = ∑ j, (deg (flipBoard M) j:ℤ)*w j := last M w

theorem load_square (M : Board n) (w : Fin n → ℤ) :
    ∑ i, load M w i * load M w i =
    ∑ j, w j * load (flipBoard M) (load M w) j := by
  have a := swap M (fun i j => w j * load M w i)
  unfold edges at a
  simp only [←sum_mul,←mul_sum] at a
  exact a

theorem pair_price (h : Dense e M) (w : Fin n → ℤ) (pw : ∀ j, 0 ≤ w j)
    {u : ℤ} (b : ∑ j, w j ≤ u) :
    ∑ i, (load M w i * load M w i - load M w i) ≤
    ∑ j, ((u-1)*w j + ((deg (flipBoard M) j:ℤ)-1)*w j*(w j-1)) := by
  rw [sum_sub_distrib,load_square,load_sum,←sum_sub_distrib]
  apply sum_le_sum
  intro j _
  have z := (charge (reverse h) j w pw).trans (add_le_add (le_refl _) b)
  have t := mul_le_mul_of_nonneg_left z (pw j)
  change w j * load (flipBoard M) (load M w) j ≤ _ at t
  linarith

theorem linear_lower (a t : ℤ) : 2*t*a - t*(t+1) ≤ a*a-a := by
  have v : 0 ≤ (a-t)*(a-t-1) := by
    by_cases l : a ≤ t
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  linarith

theorem pair_bill (h : Dense e M) (w : Fin n → ℤ) (pw : ∀ j, 0 ≤ w j)
    {u : ℤ} (b : ∑ j, w j ≤ u) (t : Fin n → ℤ) :
    edges M (fun i j => 2*t i*w j) - (∑ i, t i*(t i+1)) -
      ∑ j, ((u-1)*w j + ((deg (flipBoard M) j:ℤ)-1)*w j*(w j-1)) ≤ 0 := by
  rw [sub_nonpos]
  refine le_trans ?_ (pair_price h w pw b)
  unfold edges
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [←mul_sum]
  exact linear_lower _ _

/-- Truncate the board by deleting the support of a single row. -/
theorem outside (h : Dense e M) (i : Fin n) :
    10 * (e:ℤ) ≤ (n:ℤ)^2+39*n-40 + (deg M i:ℤ)^2 + (11-2*(n:ℤ))*deg M i := by
  let w (j : Fin n) : ℤ := if j ∈ adj M i then 0 else 1
  have c (j : Fin n) : w j = 1 - (if j ∈ adj M i then (1:ℤ) else 0) := by
    unfold w;split <;> decide
  have sw : ∑ j, w j = (n:ℤ)-deg M i := by
    simp_rw [c]
    rw [sum_sub_distrib, ← sum_filter]
    simp [deg]
  have a := pair_price h w (fun j => by unfold w;split <;> decide) sw.le
  have idm (j : Fin n) : ((deg (flipBoard M) j:ℤ)-1)*w j*(w j-1)=0 := by
    unfold w
    split <;> ring
  simp only [idm,add_zero,←mul_sum,sw] at a
  have empty : load M w i = 0 := sum_eq_zero (fun j hj => by simp [w,hj])
  have r := sum_le_sum (s:=univ) (f:=fun k =>
    10*load M w k-30+(if k=i then 30 else 0))
    (g:=fun k => load M w k * load M w k - load M w k) (by
      intro k _
      by_cases t : k=i
      · subst k; rw [empty];simp
      rw [ite_eq_right t,add_zero]
      exact linear_lower _ 5)
  have l := r.trans a
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,sum_ite_eq',mem_univ,ite_true,load_sum] at l
  have wr (j : Fin n) : (deg (flipBoard M) j:ℤ)*w j =
      (deg (flipBoard M) j:ℤ) -
      (if j ∈ adj M i then (deg (flipBoard M) j:ℤ) else 0) := by
    unfold w;split <;> ring
  simp_rw [wr] at l
  rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,degrees,count_flip] at l
  have q := codegree h i
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at q
  change _ - (deg M i:ℤ) ≤ _ at q
  linarith [h.large]

theorem seven (h : Dense e M) (s : 19 ≤ n)
    (a : (n:ℤ)^2 + 23*n + 112 < 10*e) (i : Fin n) : deg M i ≤ 7 := by
  have b : deg M i ≤ n := (card_le_univ _).trans (by simp)
  by_contra! c
  have z : 0 ≤ ((deg M i:ℤ)-8)*(2*(n:ℤ)-19-deg M i) :=
    mul_nonneg (by omega) (by omega)
  linarith [outside h i]

def width (n e b : ℕ) : Prop :=
  7 ≤ b ∧ ((n:ℤ)*((n:ℤ)+41)-12*e < ((b:ℤ)-5)*((b:ℤ)-6) ∨
    (19 ≤ n ∧ (n:ℤ)^2 + 23*n + 112 < 10*e))
instance (n e b : ℕ) : Decidable (width n e b) := by unfold width; infer_instance

theorem small_degrees {b : ℕ} (h : Dense e M) (u : width n e b) (i : Fin n) :
    deg M i ≤ b := by
  have l : slip (deg M i) ≤ ∑ j, slip (deg M j) :=
    single_le_sum (fun k _ => slip_ok (deg M k)) (mem_univ i)
  obtain ⟨p,q|⟨v,z⟩⟩ := u
  case inr => exact (seven h v z i).trans p
  by_contra! w
  have r := (l.trans (slip_sum h)).trans_lt q
  apply (not_le.mpr r)
  unfold slip
  exact mul_le_mul (by omega) (by omega) (by omega) (by omega)

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle
