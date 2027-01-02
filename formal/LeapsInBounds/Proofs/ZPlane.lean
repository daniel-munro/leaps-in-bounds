import LeapsInBounds.Proofs.ZMask

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Thirteen
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}
variable {p : I → F} {R : F}

/-- Slots hold base 65536 digits. -/
def table (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * 65536^i
def plane (n : ℕ) (f : ℕ → ℕ) := table (2^n) f

theorem table_head (n : ℕ) (f : ℕ → ℕ) :
    table (n+1) f = f 0 + 65536 * table n (fun j => f (j+1)) := by
  unfold table
  rw [sum_range_succ',pow_zero,mul_one,add_comm,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem table_high {f : ℕ → ℕ} {n i : ℕ}
    (h : ∀ j < n, f j < 65536) (hi : i < n) :
    (table n f).testBit (16*i+15) = true ↔ 32768 ≤ f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [table_head]
    have l := h 0 (by omega)
    cases i with
    | zero =>
      have e (b : ℕ) : (f 0 + 65536*b) % 2^16 = f 0 := by omega
      have d (b : ℕ) : (f 0 + 65536*b).testBit 15 = (f 0).testBit 15 := by
        have t := Nat.testBit_mod_two_pow (f 0 + 65536*b) 16 15
        rw [e] at t
        exact t.symm
      change (_:ℕ).testBit 15 = true ↔ _
      rw [d,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
      omega
    | succ i =>
      have e (b : ℕ) : (f 0 + 65536*b) / 2^16 = b := by omega
      rw [show 16*(i+1)+15=16*i+15+16 by omega, ←Nat.testBit_div_two_pow,e]
      exact ih (f:=fun j => f (j+1)) (fun j hj => h _ (by omega)) (by omega)

theorem plane_cut (n : ℕ) (f : ℕ → ℕ) :
    plane (n+1) f = plane n f + (plane n (fun i => f (2^n+i)) <<< (16*2^n)) := by
  unfold plane table
  rw [pow_succ (2:ℕ) n,Nat.mul_two,sum_range_add,Nat.shiftLeft_eq,pow_mul,
    sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add]
  change _ = _ * 65536^(2^n)
  ring

theorem plane_eq (n : ℕ) {f g : ℕ → ℕ} (h : ∀ i < 2^n, f i = g i) :
    plane n f = plane n g := by
  unfold plane table
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem plane_plus (n : ℕ) (f g : ℕ → ℕ) :
    plane n f + plane n g = plane n (fun i => f i + g i) := by
  unfold plane table
  simp only [add_mul,sum_add_distrib]

theorem plane_times (n c : ℕ) (f : ℕ → ℕ) :
    c * plane n f = plane n (fun i => c*f i) := by
  unfold plane table
  simp only [mul_sum,mul_assoc]

theorem plane_nil (n : ℕ) : plane n (fun _ => 0) = 0 := by simp [plane,table]

theorem plane_single (f : ℕ → ℕ) : plane 0 f = f 0 := by simp [plane,table]

theorem marks_prev (n z : ℕ) : marks (n+1) z =
    if z.testBit n then insert n (marks n z) else marks n z := by
  unfold marks
  rw [range_add_one,filter_insert]

theorem marks_low {n z : ℕ} (l : z < 2^n) : marks (n+1) z = marks n z := by
  rw [marks_prev,Nat.testBit_lt_two_pow l]
  rfl

theorem marks_high {n z : ℕ} (l : z < 2^n) :
    marks (n+1) (2^n+z) = insert n (marks n z) := by
  have same : marks n (2^n+z) = marks n z := by
    ext i
    rw [mark_iff,mark_iff]
    by_cases lt : i < n
    · rw [Nat.testBit_two_pow_add_gt lt]
    · simp [lt]
  rw [marks_prev,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow l,same]
  rfl

theorem pop_low {n z : ℕ} (l : z < 2^n) : pop (n+1) z = pop n z := by
  rw [pop_eq,marks_low l,pop_eq]

theorem pop_high {n z : ℕ} (l : z < 2^n) : pop (n+1) (2^n+z) = pop n z + 1 := by
  rw [pop_eq,marks_high l,pop_eq,card_insert_of_notMem (by simp)]

end Thirteen

end LeapsInBounds.Proofs.EdgeNeighborhood
