import LeapsInBounds.Proofs.ZLevel

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Thirteen
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}
variable {p : I → F} {R : F}

def grades : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a =>
    let v := grades n a
    let extra := if a.testBit n then fill n else 0
    v + ((v + extra) <<< (16*2^n))

theorem pop_cross (a : ℕ) {n z : ℕ} (l : z < 2^n) :
    pop (n+1) ((2^n+z) &&& a) = pop n (z &&& a) + if a.testBit n then 1 else 0 := by
  have f : marks n ((2^n+z) &&& a) = marks n (z &&& a) := by
    ext i
    rw [mark_iff,mark_iff]
    by_cases h : i < n
    · rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_two_pow_add_gt h]
    · simp [h]
  rw [pop,Nat.testBit_and,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow l,
    pop_eq,f,pop_eq]
  simp

theorem grades_ok (a n : ℕ) : grades n a = plane n (fun i => pop n (i &&& a)) := by
  induction n with
  | zero => rw [plane_single];rfl
  | succ n ih =>
    rw [grades,ih,plane_cut]
    dsimp only
    have e : (if a.testBit n then fill n else 0) =
        plane n (fun _ => if a.testBit n then 1 else 0) := by
      split
      · exact fill_eq n
      · exact (plane_nil n).symm
    rw [e,plane_plus]
    congr 1
    · apply plane_eq
      intro i hi
      rw [pop,Nat.testBit_and,Nat.testBit_lt_two_pow hi]
      simp
    · congr 1
      apply plane_eq
      exact fun i hi => (pop_cross a hi).symm

theorem weight_at_most (a : ℕ) : weight a ≤ 13 := by
  rw [weight,pop_eq]
  exact (card_le_card (cells_all a)).trans_eq (card_range _)

theorem inter_le (i a : ℕ) : weight (i &&& a) ≤ weight a := by
  simp only [weight,pop_eq]
  change (cells (i &&& a)).card ≤ (cells a).card
  rw [overlap]
  exact card_le_card inter_subset_right

theorem reverse_grades (a : ℕ) : weight a * fill 13 - grades 13 a =
    plane 13 (fun i => weight a - weight (i &&& a)) := by
  rw [fill_eq,grades_ok,plane_times]
  apply Nat.sub_eq_of_eq_add
  rw [plane_plus]
  apply plane_eq
  intro i _
  rw [mul_one]
  exact (Nat.sub_add_cancel (inter_le i a)).symm

def exceeds (v k n : ℕ) : Bool :=
  decide (n ≤ 32768) &&
    let L := 32768 * level 13 k
    (v + (32768-n)*fill 13) &&& L == L

theorem exceeds_ok {v k b i : ℕ} {f : ℕ → ℕ}
    (pass : exceeds v k b = true) (eq : v = plane 13 f)
    (small : ∀ z < 8192, f z < 32768) (hi : i < 8192) (sz : weight i = k) : b ≤ f i := by
  unfold exceeds at pass
  obtain ⟨h,u⟩ := Bool.and_eq_true_iff.mp pass
  have low := of_decide_eq_true h
  have ok := eq_of_beq u
  change (v+(32768-b)*fill 13) &&& (32768*level 13 k) = (32768*level 13 k) at ok
  rw [eq,fill_eq,plane_times,plane_plus,level_eq,plane_times] at ok
  have t := congrArg (fun v : ℕ => v.testBit (16*i+15)) ok
  have bar : (plane 13 (fun j => 32768 * lane 13 k j)).testBit (16*i+15) = true := by
    apply (table_high _ hi).mpr
    · unfold weight at sz
      simp [lane,sz]
    · intros
      unfold lane
      split <;> decide
  rw [Nat.testBit_and,bar,Bool.and_true] at t
  have cap : ∀ j < 8192, f j + (32768-b)*1 < 65536 := by
    intro j hj
    have := small j hj
    omega
  have e := (table_high cap hi).mp t
  omega

end Thirteen

end LeapsInBounds.Proofs.EdgeNeighborhood
