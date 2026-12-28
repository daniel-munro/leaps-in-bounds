module
public import LeapsInBounds.Proofs.ThirdSizes

/-!
Keeping the sum of two block sizes fixed, the determinant is affine
in their product. At a possible maximum the two inequalities below
certify a lower bound for the loss from reversing either move.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.Third
open Matrix Finset

set_option maxHeartbeats 1500000

variable {u W U : ℝ} {a b c d : ℕ} {L : List ℕ}

def slope (u : ℝ) (L : List ℕ) := (8 - 16*part u L)*mult u L

def rising (u W U P : ℝ) (a b : ℕ) : Prop :=
  (U-W)*(q u a * q u b)^2 + 4*P*u*(q u a+q u b) ≤ 16*U*(q u a*q u b)

def falling (u W U P : ℝ) (b : ℕ) : Prop :=
  (U-W)*(q u 0 * q u b)^2 + 16*U*(q u 0*q u b) ≤ 4*P*u*(q u 0+q u b)

def controlled (u W U : ℝ) (L : List ℕ) : Prop :=
  value u L ≤ W ∨ (value u L = U ∧
    ∀ a ∈ L, 0 < a → falling u W U (mult u L) a ∧
      ∀ b ∈ L, 0 < b → rising u W U (mult u L) a b)

theorem controlled_perm {M : List ℕ} (p : L.Perm M) :
    controlled u W U L ↔ controlled u W U M := by
  unfold controlled
  simp only [value_perm u p,show mult u L = mult u M from (p.map _).prod_eq,p.mem_iff]

theorem pair_value (hu : 0 < u) (a b : ℕ) (t : List ℕ) :
    value u (a :: b :: t) =
      mult u t * (q u a*q u b*(1-part u t) - (a:ℝ)*q u b - (b:ℝ)*q u a) := by
  have ha := (qpos hu a).ne'
  have hb := (qpos hu b).ne'
  simp only [value,mult,part,List.map_cons,List.prod_cons,List.sum_cons,r]
  field_simp
  ring

theorem pair_move (hu : 0 < u) (h : a+b = c+d) (t : List ℕ) :
    value u (c :: d :: t) - value u (a :: b :: t) =
      ((c:ℝ)*d - (a:ℝ)*b) * slope u t := by
  rw [pair_value hu,pair_value hu]
  have he : (a:ℝ)+b = (c:ℝ)+d := by exact_mod_cast h
  unfold slope q
  rw [show (d:ℝ) = a+b-c by linarith]
  ring

theorem slope_eq (hu : 0 < u) (a b : ℕ) (t : List ℕ) :
    slope u t * (q u a*q u b)^2 =
      16*value u (a::b::t)*(q u a*q u b) -
        4*mult u (a::b::t)*u*(q u a+q u b) := by
  rw [pair_value hu]
  have he : mult u (a::b::t) = q u a*(q u b*mult u t) := rfl
  rw [he]
  unfold slope q
  ring

theorem protect_up (hu : 0 < u) (h : controlled u W U (a::b::L))
    (ha : 0 < a) (hb : 0 < b) {z t : ℝ} (hz : 1 ≤ z)
    (hmove : value u (a::b::L) - t = z*slope u L) (hs : 0 ≤ slope u L) : t ≤ W := by
  rcases h with le|⟨eq,h⟩
  · linarith [mul_nonneg (show 0 ≤ z by linarith) hs]
  have e := (h a (by simp) ha).2 b (by simp) hb
  unfold rising at e
  have he := slope_eq hu a b L
  rw [eq] at he
  have hp := sq_pos_of_pos (mul_pos (qpos hu a) (qpos hu b))
  have hh : U-W ≤ slope u L := le_of_mul_le_mul_right (by linarith) hp
  linarith [mul_le_mul_of_nonneg_right hz hs]

theorem protect_down (hu : 0 < u) (h : controlled u W U (0::b::L))
    (hb : 0 < b) {z t : ℝ} (hz : 1 ≤ z)
    (hmove : value u (0::b::L) - t = z*(-slope u L)) (hs : slope u L ≤ 0) : t ≤ W := by
  rcases h with le|⟨eq,h⟩
  · linarith [mul_nonneg (show 0 ≤ z by linarith) (neg_nonneg.mpr hs)]
  have e := (h b (by simp) hb).1
  unfold falling at e
  have he := slope_eq hu 0 b L
  rw [eq] at he
  have hp := sq_pos_of_pos (mul_pos (qpos hu 0) (qpos hu b))
  have hh : U-W ≤ -slope u L := le_of_mul_le_mul_right (by linarith) hp
  linarith [mul_le_mul_of_nonneg_right hz (neg_nonneg.mpr hs)]

end LeapsInBounds.Proofs.Third
