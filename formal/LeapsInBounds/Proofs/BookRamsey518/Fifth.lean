module

public import LeapsInBounds.Proofs.BookRamsey518.FourReg

@[expose] public section

/-!
# The fifth trace for a four-regular graph on at most eighteen vertices
-/

namespace LeapsInBounds.Proofs.BookRamsey518

open Finset Matrix

namespace FourReg

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def walk (G : Matrix ι ι ℤ) (v : ι → ℤ) (y : ι) := ∑ z, G y z * v z
variable {G : Matrix ι ι ℤ} (u : FourReg G)
include u

omit [DecidableEq ι] in
theorem swap (v w : ι → ℤ) :
    (∑ y, v y * walk G w y) = ∑ y, w y * walk G v y := by
  unfold walk
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
  rw [u.symm y z]; ring

theorem third (x y : ι) :
    walk G ((G^2) x) y = 4 + 3 * G x y - (G^2) x y - walk G (far G x) y := by
  have e (z : ι) : (G^2) x z =
      1 + (if z=x then 3 else 0) - G x z - far G x z := by
    unfold far
    by_cases n : x = z
    · subst z; simp
    · simp only [ite_eq_right n, ite_eq_right (Ne.symm n)]; ring
  have delta : (∑ z, G y z * (if z=x then 3 else 0)) = 3 * G x y := by
    simp [mul_ite,u.symm y x,mul_comm]
  calc
    _ = ∑ z, G y z * (1 + (if z=x then 3 else 0) - G x z - far G x z) :=
      sum_congr rfl fun z _ => by rw [e]
    _ = _ := by
      simp only [mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib]
      rw [u.four,delta,← u.second y x,u.second_symm y x]; rfl

theorem moment (x : ι) :
    (∑ y, (G^2) x y * (4 + 3 * G x y - (G^2) x y)) = 36 := by
  have pt (y : ι) : (G^2) x y * (4 + 3 * G x y - (G^2) x y) =
      3 * (G^2) x y - (if x = y then 12 else 0) := by
    by_cases e : x=y
    · subst y; norm_num [u.second_diag,u.loop]
    · simp only [ite_eq_right e]
      obtain ⟨lo,hi⟩ := u.second_le e
      rcases u.bin x y with q|q
      · rw [q] at hi ⊢
        have cap : (G^2) x y ≤ 1 := by omega
        interval_cases (G^2) x y <;> norm_num
      · rw [show (G^2) x y = 0 by omega];ring
  simp_rw [pt]
  rw [sum_sub_distrib,← mul_sum,u.second_sum];simp

variable (hi : Fintype.card ι ≤ 18)
include hi

theorem far_empty {x y : ι} (e : far G x y ≠ 0) :
    walk G (far G x) y = 0 := by
  apply sum_eq_zero
  intro z _
  by_cases eq : y=z
  · simp [eq,u.loop]
  have sub : ({y,z} : Finset ι) ⊆ univ := subset_univ _
  have s := sum_le_sum_of_subset_of_nonneg sub (f:=far G x)
    (fun i _ _ => u.far_nonneg x i)
  simp only [sum_insert (show y ∉ ({z} : Finset ι) by simp [eq]),sum_singleton,u.far_sum] at s
  have := u.far_nonneg x y
  have := u.far_nonneg x z
  have zero : far G x z = 0 := by omega
  simp [zero]

theorem to_far (x : ι) :
    (∑ y, (G^2) x y * walk G (far G x) y) = 4 * ((Fintype.card ι : ℤ) - 17) := by
  rw [u.swap,← u.far_sum x,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases e : far G x y = 0
  · simp [e]
  obtain ⟨no1,no2⟩ := u.far_zero e
  rw [u.third,no1,no2,u.far_empty hi e]
  ring

theorem fifth (x : ι) : (G ^ 5) x x = 36 - 4 * ((Fintype.card ι : ℤ) - 17) := by
  have eq : G ^ 5 = G ^ 2 * (G * G ^ 2) := by
    rw [← pow_succ',← pow_add]
  rw [eq,Matrix.mul_apply,← u.moment x,← u.to_far hi x,← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  have mid : (G * G ^ 2) y x = walk G ((G ^ 2) x) y := by
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun z _ => by rw [u.second_symm z x]
  rw [mid,u.third];ring

theorem impossible [Nonempty ι] : False := by
  have low : 17 ≤ Fintype.card ι := by
    obtain ⟨x⟩ := ‹Nonempty ι›
    have t := sum_nonneg (s:=univ) (f:=far G x) fun y _ => u.far_nonneg x y
    rw [u.far_sum] at t
    omega
  have five : trace (G ^ 5) =
      (Fintype.card ι : ℤ) * (36 - 4 * ((Fintype.card ι : ℤ) - 17)) := by
    simp [Matrix.trace, Matrix.diag_apply, u.fifth hi];ring
  have one : trace G = 0 := by simp [Matrix.trace,Matrix.diag_apply,u.loop]
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f := Int.castRingHom (ZMod 5)
  have e : f (trace (G ^ 5)) = f (trace G) ^ 5 := by
    rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace, Matrix.map_pow]
    exact ZMod.trace_pow_card (G.map f)
  rw [five,one] at e
  interval_cases Fintype.card ι <;> norm_num [f] at e
  · exact (by decide +revert : (612 : ZMod 5) ≠ 0) e
  · exact (by decide +revert : (576 : ZMod 5) ≠ 0) e

end FourReg

end LeapsInBounds.Proofs.BookRamsey518
