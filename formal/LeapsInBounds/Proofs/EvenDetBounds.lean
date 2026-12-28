module
public import LeapsInBounds.Proofs.EvenDetSpectrum
import all LeapsInBounds.Proofs.HadamardMaxdetUpper

/-!
# Six rounded determinant bounds
The sum of squares test only needs two integers of absolute value below 16.
The rounding uses divisibility by 2^(n-1).
-/
namespace LeapsInBounds.Proofs.EvenDetBounds
open LeapsInBounds.HadamardMaxdet LeapsInBounds.Proofs.EvenDet
open LeapsInBounds.Proofs.HadamardMaxdetUpper
set_option maxHeartbeats 2400000

private theorem certify {n D : ℕ} (hn : 34 ≤ n) (hm : n % 4 = 2) (size : n ≤ 106)
    (none : ∀ u v : Fin 16, (u.val:ℤ)^2 + (v.val:ℤ)^2 ≠ 2*(n:ℤ)-2)
    (multiple : (2:ℤ)^(n-1) ∣ (D:ℤ))
    (test : 4*(n:ℤ)*((n:ℤ)-2)^(n-1) < ((D:ℤ)+2^(n-1))^2) : UpperBound n D := by
  have ns (u v : ℤ) : u^2 + v^2 ≠ 2*(n:ℤ)-2 := by
    intro e
    have small (x : ℤ) (hx : x^2 ≤ 210) : x.natAbs < 16 := by
      by_contra! he
      have a : (16:ℤ) ≤ x.natAbs := by exact_mod_cast he
      rw [Int.natCast_natAbs] at a
      have b := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 16) a 2
      rw [sq_abs] at b
      linarith
    have a := small u (by nlinarith [sq_nonneg v])
    have b := small v (by nlinarith [sq_nonneg u])
    apply none ⟨_,a⟩ ⟨_,b⟩
    simpa only [Int.natCast_natAbs,sq_abs] using e
  intro M h
  have z := (improvement hn hm ns M h).trans_lt test
  by_contra! bad
  have dv : (2:ℤ)^(n-1) ∣ |M.det| := by
    have d := two_pow_dvd_det (by omega) M h
    rcases le_total M.det 0 with k|k
    · rw [abs_of_nonpos k]
      exact dvd_neg.mpr d
    · rwa [abs_of_nonneg k]
  have lb := Int.le_of_dvd (sub_pos.mpr bad) (dvd_sub dv multiple)
  have lt : (D:ℤ)+2^(n-1) ≤ |M.det| := by omega
  have lo := pow_le_pow_left₀ (by positivity) lt 2
  rw [sq_abs] at lo
  exact (not_le.mpr z) lo

public theorem upper_34 : UpperBound 34 79752461564920290806333440 :=
  certify (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

public theorem upper_58 : UpperBound 58 1014151324344786162331239554370277477714920218820608 :=
  certify (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

public theorem upper_70 : UpperBound 70 27869970180274536388246630775274753681422722010029717629414932480 :=
  certify (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

public theorem upper_78 : UpperBound 78 45540794166306489810532551376983319692485904568876909207645596920257183744 :=
  certify (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

public theorem upper_94 : UpperBound 94 401539148810699386699054419073196190622479012930929467521880290706030067573287470046199676928 :=
  certify (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

public theorem upper_106 : UpperBound 106 161411042127346628838207543222634607979718327424420059914795647256590474609869039209143099364793914331496448 :=
  certify (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EvenDetBounds
