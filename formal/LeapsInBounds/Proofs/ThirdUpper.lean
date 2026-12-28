module

public import LeapsInBounds.Proofs.ThirdApply
import all LeapsInBounds.Proofs.HadamardMaxdetUpper

/-!
Translate the squared bound into the original integer determinant scale.
Use pinetail-a's divisibility lemma from HadamardMaxdetUpper.
-/

namespace LeapsInBounds.Proofs.Third
open LeapsInBounds.HadamardMaxdet Matrix
open LeapsInBounds.Proofs.HadamardMaxdetUpper

set_option maxHeartbeats 1500000

private theorem no_square {U k : ℕ} (h0 : k^2 < U) (h1 : U < (k+1)^2) (z : ℤ) :
    z^2 ≠ (U:ℤ) := by
  intro e
  have hl : (k:ℤ)^2 < U := by exact_mod_cast h0
  have hh : (U:ℤ) < ((k:ℤ)+1)^2 := by exact_mod_cast h1
  rcases le_or_gt |z| (k:ℤ) with le|gt
  · have h := pow_le_pow_left₀ (abs_nonneg z) le 2
    rw [sq_abs,e] at h
    exact (not_lt.mpr h) hl
  · have h := pow_le_pow_left₀ (by positivity) (show (k:ℤ)+1 ≤ |z| by omega) 2
    rw [sq_abs,e] at h
    exact (not_lt.mpr h) hh

public theorem upper (n D W U k : ℕ) (hn : 23 ≤ n) (hm : n%4 = 3) (hw : W ≤ U)
    (hc : checked n W U = true)
    (h0 : k^2 < U) (h1 : U < (k+1)^2)
    (ht : W < (D+2^(n-1))^2)
    (hb : n^3*U < (n^3+8)*(D+2^(n-1))^2)
    (hd : D % 2^(n-1) = 0) : UpperBound n D := by
  intro M hM
  have e : M.det^2 < ((D:ℤ)+2^(n-1))^2 := by
    rcases check_order hn hw hc hm hM with lo|eq|lo
    · exact lt_of_le_of_lt lo (by exact_mod_cast ht)
    · exact (no_square h0 h1 _ eq).elim
    · have hi : (n:ℤ)^3*U < ((n:ℤ)^3+8)*((D:ℤ)+2^(n-1))^2 := by exact_mod_cast hb
      exact lt_of_mul_lt_mul_left (lo.trans_lt hi) (by positivity)
  have dv : (2:ℤ)^(n-1) ∣ |M.det| := by
    have d := two_pow_dvd_det (by omega : 1 ≤ n) M hM
    rcases le_total M.det 0 with h|h
    · rw [abs_of_nonpos h]
      exact dvd_neg.mpr d
    · rwa [abs_of_nonneg h]
  have dd : (2:ℤ)^(n-1) ∣ D := by exact_mod_cast Nat.dvd_of_mod_eq_zero hd
  by_contra! bad
  have lb := Int.le_of_dvd (sub_pos.mpr bad) (dvd_sub dv dd)
  have h := pow_le_pow_left₀ (by positivity) (show (D:ℤ)+2^(n-1) ≤ |M.det| by omega) 2
  rw [sq_abs] at h
  exact (not_lt.mpr h) e

end LeapsInBounds.Proofs.Third
