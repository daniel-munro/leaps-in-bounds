import LeapsInBounds.Proofs.ZRecState
import LeapsInBounds.Proofs.ZUnits

namespace LeapsInBounds.Proofs.EdgeNeighborhood
open Finset LeapsInBounds.Zarankiewicz Missing Thirteen
namespace Record
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable {M : Large} {i j k x y z u v w : I} {A B C D H L P T U : F}

variable {p : I → F} {R : F} {φ : ℕ → I} {L J : List ℕ}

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
def matrix (k : ℕ) (W : List ℕ) := k * grades 13 8191 + packed (fees W)

theorem vector (k : ℕ) (W : List ℕ) :
    matrix k W = plane 13 (grade k W) := by
  rw [matrix,grades_ok,packed_ok,plane_times,plane_plus]
  apply plane_eq
  intro z hz
  have a : z &&& 8191 = z := (smaller hz).mp (by rw [all_points];exact cells_all _)
  rw [a]
  rfl

def remaining (k : ℕ) (φ : ℕ → I) (W : List ℕ) (Y : F) :=
  k*Y.card + bill φ (fees W) Y

theorem res_board (r : State u p D C P φ L) {z} (l : z<8192) (k : ℕ) (W : List ℕ) :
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
    grade k W z ≤ k*13 + maxScore (fees W) :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (weight_at_most z)) (score_le _ _)

end Record

end LeapsInBounds.Proofs.EdgeNeighborhood
