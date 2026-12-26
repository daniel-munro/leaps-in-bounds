module

public import LeapsInBounds.Proofs.BookRamsey520.Traces
public import LeapsInBounds.Proofs.BookRamsey520.Poly

@[expose] public section

/-!
# The upper bound of 50 for the five-page and twenty-page books
-/

namespace LeapsInBounds.Proofs.BookRamsey520

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 50
variable {A : V → V → ℤ}


open Real

noncomputable def estimate (r q u : ℝ) :=
  207 + 4 * (2573 / 5000) / 65 * (2*r - 172) +
    16 * (39 / 100) / 65 ^ 2 * (2*u + 5*q - 688)

theorem impossible_sign (r q u : ℝ) (p : ℕ) (r0 : 2 ≤ r) (r1 : r ≤ 200)
    (q0 : 200 ≤ q) (q1 : q ≤ 800) (u0 : 0 ≤ u) (u1 : u + q ≤ 800)
    (alt : r ≤ 140 ∨ q + 3*r ≤ 920)
    (est : |(2 * (p:ℝ) - 49) * √65 - estimate r q u| ≤ 49 * (7 / 5000) * √65) :
    False := by
  have lo : (806225/100000:ℝ) ≤ √65 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 65), Real.sqrt_nonneg (65:ℝ)]
  have hi : √65 ≤ (806226/100000:ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 65), Real.sqrt_nonneg (65:ℝ)]
  obtain ⟨a,b⟩ := abs_le.mp est
  have lb : 25 * √65 < (2*(p:ℝ)-49) * √65 := by
    unfold estimate at a
    linarith only [a,r0,q0,u0,hi]
  have ub : (2*(p:ℝ)-49) * √65 < 27 * √65 := by
    unfold estimate at b
    rcases alt with alt|alt
    · linarith only [b,alt,u1,q1,lo]
    · linarith only [b,alt,r1,u1,lo]
  have p0 := lt_of_mul_lt_mul_right lb (Real.sqrt_nonneg 65)
  have p1 := lt_of_mul_lt_mul_right ub (Real.sqrt_nonneg 65)
  have p2 : 37 < p := by exact_mod_cast (by linarith : (37:ℝ) < (p:ℝ))
  have p3 : p < 38 := by exact_mod_cast (by linarith : (p:ℝ) < 38)
  omega

set_option maxHeartbeats 900000 in
theorem no_avoiding (h : Avoiding 4 19 A) : False := by
  have cert := regular_sign_sum (n:=20) (k:=19) (r:=4) (N:=50) (by decide) h (regular h)
    (by norm_num [beta]) (2573/5000) (39/100) (7/5000) (by have q := poly; norm_num [beta] at q ⊢; exact q)
  obtain ⟨p,hp⟩ := cert
  have t0 := trace0 h
  have t1 := trace1 h
  have t2 := trace2 h
  have est : |(2 * (p:ℝ) - 49) * √65 - estimate (R A) (Q A) (U A)| ≤ 49 * (7/5000) * √65 := by
    norm_num [beta] at hp t0 t1 t2
    rw [t0,t1,t2] at hp
    unfold estimate
    norm_num at hp ⊢
    exact hp
  have rr := R_range h
  have qq := Qbounds h
  have uu := Ubounds h
  refine impossible_sign (R A) (Q A) (U A) p (by exact_mod_cast rr.1) (by exact_mod_cast rr.2)
    (by exact_mod_cast qq.1) (by exact_mod_cast qq.2) (by exact_mod_cast uu.1)
    (by exact_mod_cast uu.2) ?_ est
  rcases main_or h with e|e
  · left; exact_mod_cast e
  · right; exact_mod_cast e

theorem book_ramsey_5_20_upper : LeapsInBounds.BookRamsey.UpperBound 5 20 50 :=
  upperBound_of_no_avoiding (r:=4) (b:=19) (by decide) (by decide) (fun _ => no_avoiding)

end LeapsInBounds.Proofs.BookRamsey520
