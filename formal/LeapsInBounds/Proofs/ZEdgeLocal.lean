module

public import LeapsInBounds.Proofs.ZEdgeCorners

@[expose] public section
namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000


/-- Degree excess relative to the registered 13-regular construction. -/
def a (e : ℕ) : ℤ := (e:ℤ)-13
def low (e : ℕ) : ℤ := if e=12 then 1 else 0
def bonus (e : ℕ) : ℤ := a e * (a e - 1) - 2*low e

def small (M : Large) : ℤ := ∑ j, low (deg M j)
def reserve (M : Large) : ℤ := ∑ j, bonus (deg M j)
def S (M : Large) (i : I) : ℤ := ∑ j ∈ adj M i, a (deg (flipBoard M) j)
def X (M : Large) (i : I) : ℤ := ∑ j ∈ adj M i, low (deg (flipBoard M) j)

theorem bonus_nonneg (e : ℕ) : 0 ≤ bonus e := by
  unfold bonus a low
  split
  · subst e
    norm_num
  · by_cases z : e ≤ 13
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos
        (show (0:ℤ) ≤ 13-e by omega) (show (e:ℤ)-13-1 ≤ 0 by omega)]
    · nlinarith [mul_nonneg (show (0:ℤ) ≤ e-13 by omega) (show (0:ℤ) ≤ e-13-1 by omega)]

private theorem bonus_min (e : ℕ) : 4*a e + 10*low e - 6 ≤ bonus e := by
  unfold bonus a low
  split
  · subst e
    norm_num
  · by_cases z : e ≤ 15
    · nlinarith [mul_nonneg (show (0:ℤ) ≤ 15-e by omega) (show (0:ℤ) ≤ 16-e by omega)]
    · nlinarith [mul_nonneg (show (0:ℤ) ≤ e-15 by omega) (show (0:ℤ) ≤ e-16 by omega)]

theorem reserve_nonneg (M : Large) : 0 ≤ reserve M :=
  sum_nonneg fun _ _ => bonus_nonneg _

theorem charge (M : Large) (i : I) :
    4*S M i + 10*X M i - 6*(deg M i:ℤ) ≤ reserve (flipBoard M) := by
  have t := sum_le_sum (s:=adj M i) (fun j _ => bonus_min (deg (flipBoard M) j))
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,mul_comm _ (6:ℤ)] at t
  exact t.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => bonus_nonneg _))

theorem x_bound (M : Large) (i : I) : X M i ≤ deg M i := by
  have t := sum_le_sum (s:=adj M i)
    (fun j _ => show low (deg (flipBoard M) j) ≤ 1 by unfold low;split <;> omega)
  rw [sum_const,nsmul_eq_mul,mul_one] at t
  exact t

private theorem cell_formula (d e : ℕ) (hd : 12 ≤ d) (he : 12 ≤ e) :
    allowance (d-1) (e-1) = (((d:ℤ)-5)*8+36) + ((d:ℤ)-5)*a e +
      (if d=12 then 1 else low e) := by
  unfold allowance a low
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  have e1 : d-1=11 ↔ d=12 := by omega
  have e2 : e-1=11 ↔ e=12 := by omega
  simp only [e1,e2]
  split_ifs <;> first | omega | ring

def top (d : ℕ) (s x : ℤ) : ℤ :=
  (d:ℤ)*(((d:ℤ)-5)*8+36)+((d:ℤ)-5)*s+(if d=12 then (d:ℤ) else x)

theorem local_cap {M : Large} (z11 : UpperBound 11 4 86) (z12 : UpperBound 12 4 100)
    (cl : clear M 5 univ univ) (i : I) (hi : 12 ≤ deg M i)
    (hj : ∀ j, 12 ≤ deg (flipBoard M) j) :
    (∑ j ∈ adj M i, corners M i j) ≤ top (deg M i) (S M i) (X M i) := by
  have h := sum_le_sum (s:=adj M i) (fun j h =>
    (corner_bound z11 z12 cl i j h hi (hj j)).trans_eq (cell_formula _ _ hi (hj j)))
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
  unfold top S X
  split
  next hh =>
    simp only [hh,ite_true,sum_const,nsmul_eq_mul,mul_one,← show deg M i = (adj M i).card from rfl] at h ⊢
    exact h
  next hh =>
    simp only [ite_eq_right hh] at h
    exact h

def tan (d : ℕ) : ℤ := if d=18 then 12 else if d≤13 then (d:ℤ)-4 else (d:ℤ)-5

theorem local_bound {M : Large} (z11 : UpperBound 11 4 86) (z12 : UpperBound 12 4 100)
    (cl : clear M 5 univ univ) (i : I) (hi : 12 ≤ deg M i)
    (hj : ∀ j, 12 ≤ deg (flipBoard M) j) (t : ℤ) :
    2*t*((deg M i:ℤ)*12+S M i)-17*(t*(t+1)) ≤ top (deg M i) (S M i) (X M i) := by
  have h := (corner_lower M i t).trans (local_cap z11 z12 cl i hi hj)
  rw [common_sum M i hj] at h
  have g : ∀ j, ((deg (flipBoard M) j:ℤ)-1) = 12+a (deg (flipBoard M) j) := by
    intro j
    unfold a
    omega
  simp only [g,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  exact h

theorem numerical (d : ℕ) (s x r : ℤ) (hd : 12 ≤ d) (hd' : d ≤ 18)
    (hx : x ≤ d) (hr : 4*s+10*x-6*(d:ℤ) ≤ r)
    (h : 2*tan d*((d:ℤ)*12+s)-17*(tan d*(tan d+1)) ≤ top d s x) :
    s ≤ 3+2*low d ∧ (r ≤ 12 → s ≤ 2+2*low d) := by
  interval_cases d <;> norm_num [low,tan,top] at * <;> omega

end LeapsInBounds.Proofs.EdgeNeighborhood
