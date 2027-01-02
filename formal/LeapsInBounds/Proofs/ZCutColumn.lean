import LeapsInBounds.Proofs.ZCutNine

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Cut
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F}


/-- Weight of the missing positions in a column. -/
def credit (p : I → F) (D : F) (j : I) : ℤ :=
  ∑ x ∈ pen p D j, (4 - (p x).card : ℤ)

theorem sum_credit (sub : ∀ x ∈ D, p x ⊆ P) :
    (∑ j ∈ P, credit p D j) =
    ∑ i ∈ D, ((p i).card:ℤ) * (4 - (p i).card) := by
  unfold credit pen
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub _ hi),sum_const,nsmul_eq_mul]

theorem small_cost (b : ℕ) : (b:ℤ)*(4-b) ≤ 3*(4-b) := by
  rcases le_or_gt b 3 with l|l
  · exact mul_le_mul_of_nonneg_right (by omega) (by omega)
  · exact mul_le_mul_of_nonpos_right (by omega) (by omega)

theorem cost_sum (sub : ∀ x ∈ D, p x ⊆ P) :
    (∑ j ∈ P, credit p D j) ≤ 3*(4*(D.card:ℤ) - ↑(∑ i ∈ D, (p i).card)) := by
  rw [sum_credit sub]
  have e := sum_le_sum (s:=D) (fun i _ => small_cost (p i).card)
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm _ (4:ℤ),← Nat.cast_sum] at e
  exact e

theorem sharp_cost (sub : ∀ x ∈ D, p x ⊆ P)
    (tight : 3*(4*(D.card:ℤ) - ↑(∑ i ∈ D, (p i).card)) ≤ ∑ j ∈ P, credit p D j)
    (x) (hx : x ∈ D) : (p x).card=3 ∨ (p x).card=4 := by
  rw [sum_credit sub] at tight
  have e := sum_le_sum (s:=D.erase x) (fun i _ => small_cost (p i).card)
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm _ (4:ℤ),← Nat.cast_sum,
    card_erase_of_mem hx] at e
  rw [← add_sum_erase D (fun i => (p i).card) hx,← add_sum_erase D
    (fun i => ((p i).card:ℤ) * (4-(p i).card)) hx] at tight
  have p0 := card_pos.mpr (show D.Nonempty from ⟨x,hx⟩)
  have q : (↑(p x).card - 3 : ℤ) * (4 - ↑(p x).card) = 0 := by
    have := small_cost (p x).card
    rw [sub_mul]
    omega
  rcases mul_eq_zero.mp q with q|q <;> omega

theorem miss_pen (M : Large) (A B : F) (hj : j ∈ B) :
    pen (vacant M B) A j = vacant (flipBoard M) A j := by
  ext i
  simp [hj,flipBoard]

theorem join_mark (M : Large) (A : F) (j : I) :
    A \ marked (flipBoard M) A j = vacant (flipBoard M) A j := by
  ext i
  simp only [mem_sdiff,in_mk,in_vac]
  tauto

theorem drop_present (M : Large) (B : F) (i j : I) (h : M i j = true) :
    vacant M (B.erase j) i = vacant M B i := by
  ext z
  simp only [in_vac,mem_erase]
  exact ⟨fun r => ⟨r.1.2,r.2⟩,fun r => ⟨⟨fun e => r.2 (e.symm ▸ h),r.1⟩,r.2⟩⟩

theorem face_mass (M : Large) (A B : F) (hj : j ∈ B) :
    mass M (marked (flipBoard M) A j) (B.erase j) =
      4*(A.card:ℤ)+((B.card:ℤ)-5)*(marked (flipBoard M) A j).card -
        ↑(∑ i ∈ A, (vacant M B i).card) - credit (vacant M B) A j := by
  let R := marked (flipBoard M) A j
  have e := full_sum M R (B.erase j)
  have t (x) (hx : x ∈ R) : (vacant M (B.erase j) x).card=(vacant M B x).card := by
    rw [drop_present M B x j (in_mk.mp hx).2]
  rw [sum_congr rfl t,card_erase_of_mem hj] at e
  have h := card_pos.mpr (show B.Nonempty from ⟨j,hj⟩)
  have q := sum_sdiff (mk_sub (flipBoard M) A j) (f:=fun x => (vacant M B x).card)
  rw [join_mark] at q
  let J := vacant (flipBoard M) A j
  have w : J.card + R.card = A.card := line _ _ _
  unfold credit
  rw [miss_pen _ _ _ hj,sum_sub_distrib,sum_const,nsmul_eq_mul,← Nat.cast_sum]
  rw [Nat.cast_sub h] at e
  change (∑ x ∈ J, (vacant M B x).card) + (∑ x ∈ R, (vacant M B x).card) =
    ∑ x ∈ A, (vacant M B x).card at q
  have r := congrArg (Nat.cast : ℕ → ℤ) q
  have r' := congrArg (Nat.cast : ℕ → ℤ) w
  simp only [Nat.cast_add] at r r'
  unfold J R at r r'
  unfold R at e
  norm_num only [Nat.cast_succ,Nat.cast_zero,zero_add] at e
  linarith only [e,r,r']

theorem pivot_clear {n : ℕ} (c : ClearRect M 4 (n+1) A B) (hj : j ∈ B) :
    ClearRect M 4 n (marked (flipBoard M) A j) (B.erase j) :=
  turn (pick (turn c) hj)

theorem low_column {k : ℤ} (M : Large) (A B : F)
    (h : ∀ P ⊆ B, P.card+1=B.card → mass M A P ≤ k) (hj : j ∈ B) :
    mass M A B - k ≤ (marked (flipBoard M) A j).card := by
  have e := card_pos.mpr (show B.Nonempty from ⟨j,hj⟩)
  have t := h _ (erase_subset j B) (by rw [card_erase_of_mem hj];omega)
  rw [← mass_flip,erase_mass _ _ _ hj,mass_flip] at t
  omega

end Cut

end LeapsInBounds.Proofs.EdgeNeighborhood
