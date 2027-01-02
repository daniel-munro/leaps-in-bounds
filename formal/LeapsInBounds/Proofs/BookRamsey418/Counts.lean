module

public import LeapsInBounds.Proofs.BookRamsey418.Loss

@[expose] public section

/-!
# An integer bound on the number of heavy neighbours at high vertices
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

local notation "V" => Fin 43
variable {A : V → V → ℤ}


/-- Maximum number of neighbours of loss zero at a vertex of loss j. -/
def cap (m c d j : ℤ) :=
  let t := m - 16 + j*j + 5*j
  16 - j - max 0 (max ((t - 2*d + 5)/6) ((t-2*c-4*d+2*(j-2)+3)/4))

def compare (m b c d : ℤ) : Bool :=
  decide (19*m+6*b+18*c+36*d > 688 ∨
    b * cap m c d 2 + 2*c * cap m c d 3 + 3*d * cap m c d 4 <
        4*(43 - m + b + 2*c + 3*d))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem numeric : ((List.range 37).all fun m =>
    (List.range (m/4+1)).all fun d =>
    (List.range ((m-4*d)/3+1)).all fun c =>
    (List.range ((m-4*d-3*c)/2+1)).all fun b =>
    compare m b c d) = true := by decide +kernel

theorem limited {m b c d : ℤ} (ub : m ≤ 36) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (u : 2*b+3*c+4*d ≤ m) (t : 19*m+6*b+18*c+36*d ≤ 688) :
    b * cap m c d 2 + 2*c * cap m c d 3 + 3*d * cap m c d 4 <
        4*(43 - m + b + 2*c + 3*d) := by
  have p := numeric
  simp only [List.all_eq_true, List.mem_range] at p
  specialize p m.toNat (by omega) d.toNat (by omega) c.toNat (by omega) b.toNat (by omega)
  simp only [compare, decide_eq_true_eq, Int.toNat_of_nonneg (show 0 ≤ m by omega),
    Int.toNat_of_nonneg hb, Int.toNat_of_nonneg hc, Int.toNat_of_nonneg hd] at p
  exact p.resolve_left (by omega)

theorem ct_nonneg (A : V → V → ℤ) (j : ℤ) : 0 ≤ ct A j :=
  sum_nonneg fun _ _ => by unfold nt; split <;> norm_num

variable (h : Avoiding 3 17 A)
include h

theorem totals : (∑ i, high A i) = 43 - mass A + ct A 2 + 2*ct A 3 + 3*ct A 4 ∧
    2*ct A 2 + 3*ct A 3 + 4*ct A 4 ≤ mass A ∧
    19*mass A + 6*ct A 2 + 18*ct A 3 + 36*ct A 4 ≤ 688 := by
  have eq (i : V) : high A i = 1 - gap A i + nt A 2 i + 2*nt A 3 i + 3*nt A 4 i := by
    obtain ⟨lo,hi⟩ := small_gap h i
    unfold high nt
    interval_cases gap A i <;> norm_num
  have ge (i : V) : 2*nt A 2 i + 3*nt A 3 i + 4*nt A 4 i ≤ gap A i := by
    obtain ⟨lo,hi⟩ := small_gap h i
    unfold nt
    interval_cases gap A i <;> norm_num
  have be (i : V) : beta 43 3 17 (deg A i) =
      16 - 19*gap A i - 6*nt A 2 i - 18*nt A 3 i - 36*nt A 4 i := by
    have id : beta 43 3 17 (deg A i) = 16 - 16*gap A i - 3*(gap A i)^2 := by
      unfold beta gap; ring
    rw [id]
    obtain ⟨lo,hi⟩ := small_gap h i
    unfold nt
    interval_cases gap A i <;> norm_num
  unfold ct mass
  refine ⟨?_,?_,?_⟩
  · rw [sum_congr rfl (fun i _ => eq i)]
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]; norm_num
  · simpa only [sum_add_distrib,← mul_sum] using sum_le_sum (s:=univ) fun i _ => ge i
  · have u : 0 ≤ ∑ i, rowDeficit 3 17 A i := sum_nonneg fun i _ => row_deficit_nonnegative h i
    rw [global_deficit_sum _ _ h.symm,sum_congr rfl (fun i _ => be i)] at u
    simp only [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
    omega

end LeapsInBounds.Proofs.BookRamsey418
