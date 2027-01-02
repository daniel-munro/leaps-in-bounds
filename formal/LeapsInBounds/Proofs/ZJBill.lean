import LeapsInBounds.Proofs.ZJState

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz
namespace Span
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}
variable {p : I → F} {R : F} {φ : ℕ → I} {L J : List ℕ}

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
  if k = 8 then zone 12 a
  else if k = 1 ∨ k = 3 then weight a * fill 12 - grades 12 a
  else grades 12 a

theorem sheet_ok (k a : ℕ) : sheet k a = plane 12 (amount k a) := by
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

theorem value_board (h : Matches P φ) (w : P.card = 12) {i : ℕ} (l : i < 4096) (k a : ℕ) :
    value k (board φ a) (board φ i) = amount k a i := by
  simp only [value,amount,board_sub h w l,← board_meet h w,board_size h w]

theorem amount_le (k a i : ℕ) : amount k a i ≤ 12 := by
  have := weight_at_most a
  have := weight_at_most (i &&& a)
  unfold amount
  split_ifs <;> omega

def bill (φ : ℕ → I) (W : List Rate) (T : F) :=
  (W.map fun r => r.units * value r.kind (board φ r.key) T).sum

def score (W : List Rate) (i : ℕ) :=
  (W.map fun r => r.units * amount r.kind r.key i).sum

def packed (W : List Rate) := (W.map fun r => r.units * sheet r.kind r.key).sum

def maxScore (W : List Rate) := (W.map fun r => r.units * 12).sum

theorem bill_eq (h : Matches P φ) (w : P.card = 12) {i : ℕ} (l : i < 4096) (W : List Rate) :
    bill φ W (board φ i) = score W i := by
  simp only [bill,score,value_board h w l]

theorem packed_ok (W : List Rate) : packed W = plane 12 (score W) := by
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

variable {W : List ℕ} {u : Rules}

def fees (W : List ℕ) := W.map (fun w => Rate.mk 8 (w%4096) (w/4096))

def buy (u : Rules) (L W : List ℕ) :=
  (W.map (fun w => (w/4096)*(u.cap (w%4096) - covered L (w%4096)))).sum

def rate (u : Rules) (W : List ℕ) :=
  W.all fun w => decide (weight (w%4096) ≤ u.width-5)

theorem upper_bill (r : State u p D C P φ L) (sz : narrow L = true) (ok : rate u W = true) :
    ∑ x ∈ D \ C, bill φ (fees W) (p x) ≤ buy u L W := by
  induction W with
  | nil => simp [bill,fees,buy]
  | cons a W ih =>
    simp only [rate,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    have z := ih ok.2
    let U := board φ (a%4096)
    have v := r.game.capacity r.matchP r.space (a%4096) ok.1
    have e : (inside p (D \ C) U).card + covered L (a%4096) = (inside p D U).card := by
      rw [← r.enum.in_count r.matchP r.space sz,inside,inside,inside,
        card_filter,card_filter,card_filter]
      exact sum_sdiff r.subset
    have h : (inside p (D \ C) U).card ≤ u.cap (a%4096) - covered L (a%4096) :=
      Nat.le_sub_of_add_le (e.trans_le v)
    change ∑ x ∈ D \ C, ((a/4096) * (if p x ⊆ U then 1 else 0) +
      bill φ (fees W) (p x)) ≤
        (a/4096)*(u.cap (a%4096) - covered L (a%4096)) + buy u L W
    rw [sum_add_distrib,← mul_sum,← card_filter]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h) z

def grade (k : ℕ) (W : List ℕ) (z : ℕ) := k*weight z + score (fees W) z
def matrix (k : ℕ) (W : List ℕ) := k * grades 12 4095 + packed (fees W)

theorem vector (k : ℕ) (W : List ℕ) :
    matrix k W = plane 12 (grade k W) := by
  rw [matrix,grades_ok,packed_ok,plane_times,plane_plus]
  apply plane_eq
  intro z hz
  have a : z &&& 4095 = z := (smaller hz).mp (by rw [all_points];exact cells_all _)
  rw [a]
  rfl

def remaining (k : ℕ) (φ : ℕ → I) (W : List ℕ) (Y : F) :=
  k*Y.card + bill φ (fees W) Y

theorem res_board (r : State u p D C P φ L) {z} (l : z<4096) (k : ℕ) (W : List ℕ) :
    remaining k φ W (board φ z) = grade k W z := by
  rw [remaining,board_size r.matchP r.space,bill_eq r.matchP r.space l,grade]

theorem amount_upper (r : State u p D C P φ L) (sz : narrow L = true) (ok : rate u W = true)
    (k : ℕ) : ∑ x ∈ D \ C, remaining k φ W (p x) ≤
       k*(u.total-spent L)+buy u L W := by
  unfold remaining
  rw [sum_add_distrib,← mul_sum]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_sub_of_add_le r.leaves.2))
    (upper_bill r sz ok)

theorem grade_at (k : ℕ) (W : List ℕ) (z : ℕ) :
    grade k W z ≤ k*12 + maxScore (fees W) :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (weight_at_most z)) (score_le _ _)

end Span
end LeapsInBounds.Proofs.EdgeNeighborhood
