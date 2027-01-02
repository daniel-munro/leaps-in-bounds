import LeapsInBounds.Proofs.ZGrades

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 2000000

open Missing
namespace Thirteen
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}
variable {p : I → F} {R : F}
variable {φ : ℕ → I} {L J : List ℕ}

structure Rate where
  kind : ℕ
  key : ℕ
  units : ℕ

def value (k : ℕ) (A T : F) :=
  if k = 8 then if T ⊆ A then 1 else 0
  else if k = 1 ∨ k = 3 then A.card - (T ∩ A).card
  else (T ∩ A).card

def amount (k a i : ℕ) :=
  if k = 8 then if i &&& a = i then 1 else 0
  else if k = 1 ∨ k = 3 then weight a - weight (i &&& a)
  else weight (i &&& a)

def sheet (k a : ℕ) :=
  if k = 8 then zone 13 a
  else if k = 1 ∨ k = 3 then weight a * fill 13 - grades 13 a
  else grades 13 a

theorem sheet_ok (k a : ℕ) : sheet k a = plane 13 (amount k a) := by
  unfold sheet
  split
  next e =>
    rw [zone_test]
    apply plane_eq
    intro i _
    simp [amount,e]
  next e =>
    split
    next h =>
      rw [reverse_grades]
      apply plane_eq
      intro i _
      simp only [amount,ite_eq_right e,ite_eq_left h]
    next h =>
      rw [grades_ok]
      apply plane_eq
      intro i _
      simp only [amount,weight,ite_eq_right e,ite_eq_right h]

theorem value_board (h : Matches P φ) (w : P.card = 13) {i : ℕ} (l : i < 8192) (k a : ℕ) :
    value k (board φ a) (board φ i) = amount k a i := by
  simp only [value,amount,board_sub h w l,← board_meet h w,board_size h w]

theorem amount_le (k a i : ℕ) : amount k a i ≤ 13 := by
  have := weight_at_most a
  have := weight_at_most (i &&& a)
  unfold amount
  split_ifs <;> omega

def bill (φ : ℕ → I) (W : List Rate) (T : F) :=
  (W.map fun r => r.units * value r.kind (board φ r.key) T).sum

def score (W : List Rate) (i : ℕ) :=
  (W.map fun r => r.units * amount r.kind r.key i).sum

def packed (W : List Rate) := (W.map fun r => r.units * sheet r.kind r.key).sum

def maxScore (W : List Rate) := (W.map fun r => r.units * 13).sum

theorem bill_eq (h : Matches P φ) (w : P.card = 13) {i : ℕ} (l : i < 8192) (W : List Rate) :
    bill φ W (board φ i) = score W i := by
  simp only [bill,score,value_board h w l]

theorem packed_ok (W : List Rate) : packed W = plane 13 (score W) := by
  induction W with
  | nil =>
    have e : score [] = fun _ => 0 := funext (fun _ => rfl)
    rw [e,plane_nil]
    rfl
  | cons a t ih =>
    change a.units * sheet a.kind a.key + packed t = _
    rw [ih,sheet_ok,plane_times,plane_plus]
    apply plane_eq
    intro i _
    simp [score]

theorem score_le (W : List Rate) (i : ℕ) : score W i ≤ maxScore W := by
  induction W with
  | nil => simp [score,maxScore]
  | cons a t ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left a.units (amount_le a.kind a.key i)) ih

end Thirteen

end LeapsInBounds.Proofs.EdgeNeighborhood
