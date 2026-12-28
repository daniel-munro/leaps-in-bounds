module
public import LeapsInBounds.Proofs.ThirdReduce

/-!
Check one balanced partition for every possible number s of occupied
blocks. All comparisons are between natural numbers. Positivity of the two
possible diagonal factors justifies clearing the common denominator.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.Third
open Matrix Finset

set_option maxHeartbeats 1500000

def qi (u a : ℕ) := u + 4*a
def poly (u z k l a : ℕ) : ℕ := u^z * (qi u a ^ k * qi u (a+1) ^ l)
def base (u a : ℕ) := qi u a * qi u (a+1)
def off (u k l a : ℕ) : ℕ := k*a*qi u (a+1) + l*(a+1)*qi u a

def upTest (u W U P a b : ℕ) : Bool :=
  decide ((U-W)*(qi u a * qi u b)^2 + 4*P*u*(qi u a+qi u b) ≤ 16*U*(qi u a*qi u b))
def downTest (u W U P b : ℕ) : Bool :=
  decide ((U-W)*(qi u 0 * qi u b)^2 + 16*U*(qi u 0*qi u b) ≤ 4*P*u*(qi u 0+qi u b))

def test (u W U z k l a : ℕ) : Bool :=
  let P := poly u z k l a
  let D := base u a
  let R := off u k l a
  decide (P*D ≤ W*D + P*R) ||
    (decide (P*D = U*D + P*R) &&
      downTest u W U P a && downTest u W U P (a+1) &&
      upTest u W U P a a && upTest u W U P a (a+1) &&
      upTest u W U P (a+1) a && upTest u W U P (a+1) (a+1))

def checked (n W U : ℕ) : Bool :=
  (List.range n).all fun i =>
    let s := i+1
    test (n-3) W U (n-s) (s-n%s) (n%s) (n/s)

variable {u W U P z k l a b : ℕ}

theorem q_cast (u a : ℕ) : (qi u a : ℝ) = q u a := by simp [qi,q]

theorem up_sound (hw : W ≤ U) (he : upTest u W U P a b = true) :
    rising u W U P a b := by
  unfold upTest at he
  have e := of_decide_eq_true he
  unfold rising
  simp only [← q_cast, ← Nat.cast_sub hw]
  exact_mod_cast e

theorem down_sound (hw : W ≤ U) (he : downTest u W U P b = true) :
    falling u W U P b := by
  unfold downTest at he
  have e := of_decide_eq_true he
  unfold falling
  simp only [← q_cast, ← Nat.cast_sub hw]
  exact_mod_cast e

theorem poly_cast (u z k l a : ℕ) : (poly u z k l a : ℝ) =
    mult u (levels a z k l) := by
  have e : q (u:ℝ) 0 = u := by simp [q]
  simp only [mult,levels,List.map_append,List.map_replicate,List.prod_append,
    List.prod_replicate,poly,Nat.cast_mul,Nat.cast_pow,q_cast,e]

theorem base_pos (hu : 0 < u) (a : ℕ) : 0 < (base u a : ℝ) := by
  unfold base qi
  positivity

theorem clear_parts (hu : 0 < u) (z k l a : ℕ) :
    value u (levels a z k l) * (base u a : ℝ) + (poly u z k l a : ℝ) * off u k l a =
      (poly u z k l a : ℝ) * base u a := by
  have h0 : 0 < (u:ℝ) := by exact_mod_cast hu
  have ha := (qpos h0 a).ne'
  have hb := (qpos h0 (a+1)).ne'
  have he : r (u:ℝ) 0 = 0 := by simp [r]
  rw [value, ← poly_cast]
  simp only [part,levels,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,
    he,nsmul_eq_mul,mul_zero,zero_add,base,off,Nat.cast_mul,Nat.cast_add,q_cast]
  unfold r
  push_cast
  field_simp
  ring

theorem in_levels (hb : b ∈ levels a z k l) (hp : 0 < b) : b = a ∨ b = a+1 := by
  simp only [levels,List.mem_append,List.mem_replicate] at hb
  rcases hb with h|h|h <;> omega

theorem test_sound (hu : 0 < u) (hw : W ≤ U) (h : test u W U z k l a = true) :
    controlled u W U (levels a z k l) := by
  have hD := base_pos hu a
  have eq := clear_parts hu z k l a
  simp only [test, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h|⟨⟨⟨⟨⟨⟨eh,f0⟩,f1⟩,r00⟩,r01⟩,r10⟩,r11⟩
  · left
    have e : (poly u z k l a : ℝ)*base u a ≤ (W:ℝ)*base u a +
        (poly u z k l a : ℝ)*off u k l a := by exact_mod_cast h
    exact le_of_mul_le_mul_right (by linarith) hD
  · right
    constructor
    · have e : (poly u z k l a : ℝ)*base u a = (U:ℝ)*base u a +
          (poly u z k l a : ℝ)*off u k l a := by exact_mod_cast eh
      exact mul_right_cancel₀ hD.ne' (by linarith)
    intro i hi hi'
    rw [← poly_cast]
    constructor
    · rcases in_levels hi hi' with rfl|rfl
      · exact down_sound hw f0
      · exact down_sound hw f1
    · intro j hj hj'
      rcases in_levels hi hi' with hi|hi <;> rcases in_levels hj hj' with hj|hj <;>
        rw [hi,hj]
      · exact up_sound hw r00
      · exact up_sound hw r01
      · exact up_sound hw r10
      · exact up_sound hw r11

theorem checked_sound {n : ℕ} (hn : 23 ≤ n) (hw : W ≤ U) (h : checked n W U = true)
    (s : ℕ) (hs : 0 < s) (he : s ≤ n) :
    controlled ((n:ℝ)-3) W U (balanced n s) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [show (n:ℝ)-3 = ((n-3:ℕ):ℝ) by rw [Nat.cast_sub (by omega)]; norm_num]
  apply test_sound (by omega) hw
  exact List.all_eq_true.mp h i (List.mem_range.mpr (by omega))

end LeapsInBounds.Proofs.Third
