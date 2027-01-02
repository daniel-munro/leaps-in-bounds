module

public import LeapsInBounds.Proofs.BookRamsey719.Search

@[expose] public section

/-!
# Bit operations for a graph with at most seventeen vertices
-/

namespace LeapsInBounds.Proofs.BookRamsey719

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

/-- Place a sequence of entries in disjoint fields, least significant field first. -/
def blocks (w k : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range k, 2^(w*i) * f i

variable {w k i j : ℕ} {f : ℕ → ℕ}

theorem blocks_bound (b : ∀ i, f i < 2^w) (k : ℕ) : blocks w k f < 2^(w*k) := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    have u := Nat.mul_le_mul_left (2^(w*k)) (b k)
    unfold blocks at *
    rw [sum_range_succ,Nat.mul_succ w k,pow_add]
    rw [Nat.mul_succ] at u
    omega

theorem blocks_bit (b : ∀ i, f i < 2^w) (hj : j < w) (k i : ℕ) :
    (blocks w k f).testBit (w*i+j) = true ↔ i < k ∧ (f i).testBit j = true := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    have e : blocks w (k+1) f = 2^(w*k) * f k + blocks w k f := by
      rw [blocks, sum_range_succ, add_comm, blocks]
    rw [e,Nat.testBit_two_pow_mul_add _ (blocks_bound b k)]
    rcases lt_trichotomy i k with h|h|h
    · have l := Nat.mul_le_mul_left w h
      rw [Nat.mul_succ] at l
      rw [ite_eq_left (by omega),ih]
      simp [h,show i < k+1 by omega]
    · subst i
      simp
    have l := Nat.mul_le_mul_left w h
    rw [Nat.mul_succ] at l
    have a := Nat.testBit_lt_two_pow ((b k).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show w ≤ w*i+j-w*k by omega)))
    rw [ite_eq_right (by omega),a]
    simp [show ¬ i < k+1 by omega]

theorem rep_eq (w k v : ℕ) : v * rep w k = blocks w k (fun _ => v) := by
  induction k with
  | zero => simp [blocks,rep]
  | succ k ih =>
    rw [rep,mul_add,ih,blocks,blocks,sum_range_succ,Nat.shiftLeft_eq,one_mul,mul_comm v]

theorem rep_bit {v : ℕ} (b : v < 2^w) (hj : j < w) (k i : ℕ) :
    (v * rep w k).testBit (w*i+j) = true ↔ i < k ∧ v.testBit j = true := by
  rw [rep_eq]
  exact blocks_bit (f:=fun _ => v) (fun _ => b) hj k i

theorem diagonal_eq {v : ℕ} (b : v < 2^17) :
    diagonal v = blocks 18 17 (fun i => if v.testBit i then 1 else 0) := by
  apply Nat.eq_of_testBit_eq
  intro t
  obtain ⟨i,j,hj,rfl⟩ : ∃ i j : ℕ, j < 18 ∧ t = 18*i+j := ⟨t/18,t%18,by omega,by omega⟩
  apply Bool.eq_iff_iff.mpr
  rw [diagonal,Nat.testBit_and,Bool.and_eq_true,← one_mul (rep 18 17),
    rep_bit (by decide : 1 < 2^18) hj,Nat.testBit_one_eq_true_iff_self_eq_zero,
    blocks_bit (f:=fun i => if v.testBit i then 1 else 0)
      (fun _ => by split <;> decide) hj]
  by_cases hi : i < 17
  · by_cases h : j = 0
    · subst j
      rw [show 18*i+0 = 17*i+i by omega, rep_bit b hi]
      cases e : v.testBit i <;> simp [hi]
    simp [hi,h,apply_ite (fun x : ℕ => x.testBit j),Nat.testBit_one_eq_true_iff_self_eq_zero]
  simp [hi]

theorem mult_blocks (w k a : ℕ) (f : ℕ → ℕ) :
    blocks w k f * a = blocks w k (fun i => f i * a) := by
  simp only [blocks,sum_mul,mul_assoc]

theorem pc_eq (a : ℕ) {m : ℕ} (hm : m ≤ 17) :
    pc a m = ((range m).filter (fun i => a.testBit i)).card := by
  let v := a % (1 <<< m)
  have b : v < 2^17 := by
    unfold v
    rw [Nat.shiftLeft_eq,one_mul]
    exact (Nat.mod_lt a (by positivity)).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
  let f (i : ℕ) := if v.testBit i then 1 else 0
  have small (k : ℕ) : (∑ i ∈ range k, f i) ≤ k := by
    have t := sum_le_sum (s:=range k) (fun i _ => show f i ≤ 1 by unfold f; split <;> decide)
    simpa using t
  have eq (k : ℕ) : blocks 18 k f % 63 = (∑ i ∈ range k, f i) % 63 := by
    induction k with
    | zero => simp [blocks]
    | succ k ih =>
      have pow : 2^(18*k) % 63 = 1 := by
        rw [pow_mul,Nat.pow_mod]
        norm_num
      unfold blocks at ih ⊢
      rw [sum_range_succ,sum_range_succ,Nat.add_mod,ih,Nat.mul_mod,pow,one_mul,
        Nat.mod_mod,← Nat.add_mod]
  change diagonal v % 63 = _
  rw [diagonal_eq b,eq, Nat.mod_eq_of_lt ((small 17).trans_lt (by decide))]
  have ff : (range 17).filter (fun i => v.testBit i) =
      (range m).filter (fun i => a.testBit i) := by
    ext i
    simp only [v,Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,mem_filter,mem_range,
      Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨And.right, fun t => ⟨lt_of_lt_of_le t.1 hm,t⟩⟩
  unfold f
  rw [← sum_filter,ff]
  simp

theorem row_bit (g i j : ℕ) :
    (rowBits g i).testBit j = true ↔ j < 17 ∧ g.testBit (18*i+j) = true := by
  unfold rowBits
  rw [show 131072 = 2^17 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp

theorem small_row (g i : ℕ) : rowBits g i < 2^17 := Nat.mod_lt _ (by decide)

theorem clear_of {g x y : ℕ} (bx : x < 2^17) (by' : y < 2^17)
    (a : ∀ u, x.testBit u = true → y.testBit u = true → False)
    (b : ∀ u v, y.testBit u = true → x.testBit v = true →
      g.testBit (18*u+v) = true → False) :
    clear g x y = true := by
  have one : x &&& y = 0 := by
    apply Nat.eq_of_testBit_eq
    intro t
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_and,Bool.and_eq_true,Nat.zero_testBit,Bool.false_eq_true,iff_false]
    exact fun h => a t h.1 h.2
  have two : g &&& (x * rep 18 17) &&& (diagonal y * 131071) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro t
    obtain ⟨i,j,hj,rfl⟩ : ∃ i j : ℕ, j < 18 ∧ t = 18*i+j := ⟨t/18,t%18,by omega,by omega⟩
    have u : x < 2^18 := bx.trans (by decide)
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,rep_bit u hj,
      diagonal_eq by',mult_blocks,
      blocks_bit (f:=fun i => (if y.testBit i then 1 else 0)*131071)
        (fun _ => by split <;> decide) hj]
    simp only [Nat.zero_testBit,Bool.false_eq_true,iff_false]
    rintro ⟨⟨hg,_,hx⟩,_,hy⟩
    apply b i j _ hx hg
    by_contra z
    simp [z] at hy
  simp [clear,one,two]
end LeapsInBounds.Proofs.BookRamsey719
