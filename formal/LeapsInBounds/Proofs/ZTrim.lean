module
import all LeapsInBounds.Proofs.ZarankiewiczUpperDGH
public import LeapsInBounds.Proofs.ZEdgeFinal

@[expose] public section
namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open LeapsInBounds.Proofs.ZarankiewiczUpperDGH
set_option maxRecDepth 25000

variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

theorem ten_eleven : RBound 10 11 4 4 80 := degreeOld 90 (u:=80) rfl

theorem short_side (n : ℕ) (h : 11 ≤ n) : Cap 4 n 10 (7*(n:ℤ)+3) := by
  induction n,h using Nat.le_induction with
  | base =>
    apply cap_flip
    intro N M A B ha hb cl
    exact match_rect ten_eleven M A B ha hb cl
  | succ n h ih =>
    apply grow ih (by omega)
    push_cast
    linarith

def wide (d e : ℕ) := if d=11 then 7*((e:ℤ)-1)+3
  else if e=11 then 7*((d:ℤ)-1)+3 else allowance (d-1) (e-1)

theorem wide_symm (d e : ℕ) : wide d e = wide e d := by
  unfold wide allowance
  by_cases h : d = 11
  · subst d
    by_cases g : e = 11
    · rw [g]
    simp [g]
  by_cases g : e = 11
  · simp [g,h]
  simp only [ite_eq_right h,ite_eq_right g]
  simp only [mul_comm,or_comm]

theorem wide_rect (d e : ℕ) (p : 11 ≤ d) (q : 11 ≤ e) (g : 12 ≤ d ∨ 12 ≤ e) :
    Cap 4 (e-1) (d-1) (wide d e) := by
  unfold wide
  split
  next h =>
    subst d
    rw [show (e:ℤ) - 1 = ↑(e-1:ℕ) by omega]
    exact short_side _ (by omega)
  split
  next h =>
    subst e
    rw [show (d:ℤ) - 1 = ↑(d-1:ℕ) by omega]
    exact cap_flip (short_side _ (by omega))
  exact cap_flip (rect eleven twelve _ _ (by omega) (by omega))

theorem clipped_bound (cl : clear M 5 univ univ) (hj : j ∈ adj M i)
    (p : 11 ≤ deg M i) (q : 11 ≤ deg (flipBoard M) j)
    (g : 12 ≤ deg M i ∨ 12 ≤ deg (flipBoard M) j) :
    corners M i j ≤ wide (deg M i) (deg (flipBoard M) j) :=
  wide_rect _ _ p q g M _ _ (via_card M i j hj) (card_erase_of_mem hj) (corner_clear cl hj)

theorem touch_sum (M : Large) (i : I) :
    (∑ x ∈ rest i, common M i x) = ∑ j ∈ adj M i, ((deg (flipBoard M) j:ℤ)-1) := by
  unfold common
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have h : 0 < deg (flipBoard M) j := card_pos.mpr ⟨i,by simpa [mem_adj,flipBoard] using hj⟩
  rw [Finset.sum_boole]
  change ((via M i j).card:ℤ) = _
  rw [via_card M i j hj,Nat.cast_sub (by omega),Nat.cast_one]

theorem curve (k t : ℤ) : 2*t*k-t*(t+1) ≤ k*(k-1) := by
  by_cases h : k ≤ t
  · nlinarith [mul_nonneg (show 0 ≤ t-k by omega) (show 0 ≤ t+1-k by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ k-t by omega) (show 0 ≤ k-t-1 by omega)]

theorem trim_lower (z : I) (empty : ∀ j, M z j = false) (i : I) (iz : i ≠ z) (t : ℤ) :
    2*t*(∑ x ∈ rest i, common M i x) - 16*(t*(t+1)) ≤
    ∑ j ∈ adj M i, corners M i j := by
  have e : common M i z = 0 := by simp [common,empty]
  have m : z ∈ rest i := by simpa [rest] using Ne.symm iz
  have s : ((rest i).erase z).card = 16 := by rw [card_erase_of_mem m,rest_card]
  rw [sum_corners,← sum_erase_add _ _ m,← sum_erase_add (rest i)
    (fun x => common M i x * (common M i x-1)) m,e,zero_mul,add_zero,add_zero]
  have q := sum_le_sum (s:=(rest i).erase z) (fun x _ => curve (common M i x) t)
  rw [sum_sub_distrib,← mul_sum,sum_const,s,nsmul_eq_mul] at q
  exact q

end LeapsInBounds.Proofs.EdgeNeighborhood
