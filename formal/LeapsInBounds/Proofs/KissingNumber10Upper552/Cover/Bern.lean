import LeapsInBounds.Proofs.KissingNumber10Upper552.Imports
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
open Finset
noncomputable def bb (m i : ℕ) (s : ℝ) : ℝ := (m.choose i : ℝ) * s ^ i * (1 - s) ^ (m - i)
theorem bb_nonneg (m i : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 ≤ bb m i s := by
  unfold bb
  have : 0 ≤ 1 - s := by linarith
  positivity
theorem bb_sum (m : ℕ) (s : ℝ) : ∑ i ∈ range (m + 1), bb m i s = 1 := by
  have := (add_pow s (1 - s) m).symm
  rw [add_sub_cancel, one_pow] at this
  rw [← this]
  refine sum_congr rfl fun i _ => ?_
  unfold bb; ring
theorem expand1 (m l : ℕ) (hl : l ≤ m) (x y : ℝ) :
    (m.choose l : ℝ) * x ^ l * (x + y) ^ (m - l) =
      ∑ i ∈ range (m + 1), (i.choose l : ℝ) * ((m.choose i : ℝ) * x ^ i * y ^ (m - i)) := by
  rw [add_pow, mul_sum]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [show l + d + 1 = l + (d + 1) by ring, sum_range_add _ l (d + 1)]
  have z : ∑ i ∈ range l, (i.choose l : ℝ) * (((l + d).choose i : ℝ) * x ^ i * y ^ (l + d - i)) = 0 :=
    sum_eq_zero fun i hi => by
      simp only [mem_range] at hi
      rw [Nat.choose_eq_zero_of_lt hi]; simp
  rw [z, zero_add, show l + d - l = d by omega]
  refine sum_congr rfl fun k hk => ?_
  simp only [mem_range] at hk
  have hc : ((l + d).choose (l + k) : ℝ) * ((l + k).choose l : ℝ) = ((l + d).choose l : ℝ) * (d.choose k : ℝ) := by
    have := Nat.choose_mul (n := l + d) (k := l + k) (s := l) (by omega)
    rw [show l + d - l = d by omega, show l + k - l = k by omega] at this
    exact_mod_cast this
  rw [show l + d - (l + k) = d - k by omega, pow_add]
  linear_combination (-(x ^ l * x ^ k * y ^ (d - k))) * hc
theorem bb_left (m l : ℕ) (hl : l ≤ m) (s : ℝ) :
    bb m l (s / 2) = ∑ i ∈ range (m + 1), (i.choose l : ℝ) / 2 ^ i * bb m i s := by
  have := expand1 m l hl (s / 2) (1 - s)
  rw [show s / 2 + (1 - s) = 1 - s / 2 by ring] at this
  unfold bb
  rw [this]
  refine sum_congr rfl fun i _ => ?_
  rw [div_pow]; field_simp
theorem expand2 (m l : ℕ) (hl : l ≤ m) (x y : ℝ) :
    (m.choose l : ℝ) * (x + y) ^ l * y ^ (m - l) =
      ∑ i ∈ range (m + 1), ((m - i).choose (m - l) : ℝ) * ((m.choose i : ℝ) * x ^ i * y ^ (m - i)) := by
  have h := expand1 m (m - l) (by omega) y x
  rw [Nat.choose_symm hl, show m - (m - l) = l by omega, add_comm y x] at h
  rw [show (m.choose l : ℝ) * (x + y) ^ l * y ^ (m - l) = (m.choose l : ℝ) * y ^ (m - l) * (x + y) ^ l by ring, h,
    ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_range] at hi
  rw [show m + 1 - 1 - i = m - i by omega, Nat.choose_symm (by omega : i ≤ m), show m - (m - i) = i by omega]
  ring
theorem bb_right (m l : ℕ) (hl : l ≤ m) (s : ℝ) :
    bb m l ((1 + s) / 2) = ∑ i ∈ range (m + 1), ((m - i).choose (m - l) : ℝ) / 2 ^ (m - i) * bb m i s := by
  have := expand2 m l hl s ((1 - s) / 2)
  rw [show s + (1 - s) / 2 = (1 + s) / 2 by ring] at this
  unfold bb
  rw [show 1 - (1 + s) / 2 = (1 - s) / 2 by ring, this]
  refine sum_congr rfl fun i _ => ?_
  rw [div_pow]; field_simp
theorem mono_bern (m l : ℕ) (hl : l ≤ m) (s : ℝ) :
    (m.choose l : ℝ) * s ^ l = ∑ i ∈ range (m + 1), (i.choose l : ℝ) * bb m i s := by
  have := expand1 m l hl s (1 - s)
  rw [add_sub_cancel, one_pow, mul_one] at this
  rw [this]
  rfl
theorem bsum_left (m : ℕ) (c : ℕ → ℝ) (s : ℝ) :
    ∑ l ∈ range (m + 1), c l * bb m l (s / 2) =
      ∑ i ∈ range (m + 1), (∑ j ∈ range (m + 1), (i.choose j : ℝ) * c j / 2 ^ i) * bb m i s := by
  have : ∀ l ∈ range (m + 1), c l * bb m l (s / 2) =
      ∑ i ∈ range (m + 1), (i.choose l : ℝ) * c l / 2 ^ i * bb m i s := by
    intro l hl
    rw [bb_left m l (by simp at hl; omega), mul_sum]
    refine sum_congr rfl fun i _ => by ring
  rw [sum_congr rfl this, sum_comm]
  refine sum_congr rfl fun i _ => by rw [sum_mul]
theorem bsum_right (m : ℕ) (c : ℕ → ℝ) (s : ℝ) :
    ∑ l ∈ range (m + 1), c l * bb m l ((1 + s) / 2) =
      ∑ i ∈ range (m + 1), (∑ j ∈ range (m + 1), ((m - i).choose (m - j) : ℝ) * c j / 2 ^ (m - i)) * bb m i s := by
  have : ∀ l ∈ range (m + 1), c l * bb m l ((1 + s) / 2) =
      ∑ i ∈ range (m + 1), ((m - i).choose (m - l) : ℝ) * c l / 2 ^ (m - i) * bb m i s := by
    intro l hl
    rw [bb_right m l (by simp at hl; omega), mul_sum]
    refine sum_congr rfl fun i _ => by ring
  rw [sum_congr rfl this, sum_comm]
  refine sum_congr rfl fun i _ => by rw [sum_mul]
theorem sum_choose_lt (i n : ℕ) (hi : i < n) : ∑ j ∈ range n, (i.choose j : ℝ) = 2 ^ i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [show i + d + 1 = (i + 1) + d by ring, sum_range_add]
  have : ∑ x ∈ range d, (i.choose (i + 1 + x) : ℝ) = 0 :=
    sum_eq_zero fun x _ => by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [this, add_zero]
  exact_mod_cast Nat.sum_range_choose i
theorem sum_choose_rev (m i : ℕ) (hi : i ≤ m) :
    ∑ j ∈ range (m + 1), ((m - i).choose (m - j) : ℝ) = 2 ^ (m - i) := by
  rw [← sum_range_reflect]
  have : ∀ j ∈ range (m + 1), ((m - i).choose (m - (m + 1 - 1 - j)) : ℝ) = ((m - i).choose j : ℝ) := by
    intro j hj; simp only [mem_range] at hj
    rw [show m - (m + 1 - 1 - j) = j by omega]
  rw [sum_congr rfl this]
  exact sum_choose_lt (m - i) (m + 1) (by omega)
theorem ceil_ge (y m : ℕ) : (y : ℝ) ≤ ((y + (2 ^ m - 1)) / 2 ^ m : ℕ) * 2 ^ m := by
  have h := Nat.div_add_mod (y + (2 ^ m - 1)) (2 ^ m)
  have h2 := Nat.mod_lt (y + (2 ^ m - 1)) (Nat.two_pow_pos m)
  have h3 : y ≤ (y + (2 ^ m - 1)) / 2 ^ m * 2 ^ m := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [mul_comm]; omega
  exact_mod_cast h3
theorem core_left (m K : ℕ) (c cL : ℕ → ℕ)
    (hL : ∀ i < m + 1, cL i = ((∑ j ∈ range (m + 1), i.choose j * c j) * 2 ^ (m - i) + (2 ^ m - 1)) / 2 ^ m)
    {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ∑ i ∈ range (m + 1), ((c i : ℝ) - K) * bb m i (s / 2) ≤ ∑ i ∈ range (m + 1), ((cL i : ℝ) - K) * bb m i s := by
  rw [bsum_left]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (bb_nonneg m i h0 h1)
  simp only [mem_range] at hi
  have e1 : ∑ j ∈ range (m + 1), (i.choose j : ℝ) * ((c j : ℝ) - K) / 2 ^ i =
      (∑ j ∈ range (m + 1), (i.choose j : ℝ) * c j) / 2 ^ i - K := by
    rw [← sum_div]
    have : ∑ j ∈ range (m + 1), (i.choose j : ℝ) * ((c j : ℝ) - K) =
        ∑ j ∈ range (m + 1), (i.choose j : ℝ) * c j - K * ∑ j ∈ range (m + 1), (i.choose j : ℝ) := by
      rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun j _ => by ring
    rw [this, sum_choose_lt i (m + 1) hi]
    field_simp
  rw [e1]
  have hc := ceil_ge ((∑ j ∈ range (m + 1), i.choose j * c j) * 2 ^ (m - i)) m
  rw [← hL i hi] at hc
  push_cast at hc
  have hp : (2 : ℝ) ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [hp] at hc
  have hpos : (0 : ℝ) < 2 ^ (m - i) := by positivity
  have hpos2 : (0 : ℝ) < 2 ^ i := by positivity
  have : (∑ j ∈ range (m + 1), (i.choose j : ℝ) * c j) ≤ cL i * 2 ^ i := by
    have h' : (∑ j ∈ range (m + 1), (i.choose j : ℝ) * c j) * 2 ^ (m - i) ≤ (cL i * 2 ^ i) * 2 ^ (m - i) := by
      linarith [hc]
    exact le_of_mul_le_mul_right h' hpos
  rw [sub_le_sub_iff_right, div_le_iff₀ hpos2]
  exact this
theorem core_right (m K : ℕ) (c cR : ℕ → ℕ)
    (hR : ∀ i < m + 1, cR i = ((∑ j ∈ range (m + 1), (m - i).choose (m - j) * c j) * 2 ^ i + (2 ^ m - 1)) / 2 ^ m)
    {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ∑ i ∈ range (m + 1), ((c i : ℝ) - K) * bb m i ((1 + s) / 2) ≤ ∑ i ∈ range (m + 1), ((cR i : ℝ) - K) * bb m i s := by
  rw [bsum_right]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (bb_nonneg m i h0 h1)
  simp only [mem_range] at hi
  have e1 : ∑ j ∈ range (m + 1), ((m - i).choose (m - j) : ℝ) * ((c j : ℝ) - K) / 2 ^ (m - i) =
      (∑ j ∈ range (m + 1), ((m - i).choose (m - j) : ℝ) * c j) / 2 ^ (m - i) - K := by
    rw [← sum_div]
    have : ∑ j ∈ range (m + 1), ((m - i).choose (m - j) : ℝ) * ((c j : ℝ) - K) =
        ∑ j ∈ range (m + 1), ((m - i).choose (m - j) : ℝ) * c j - K * ∑ j ∈ range (m + 1), ((m - i).choose (m - j) : ℝ) := by
      rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun j _ => by ring
    rw [this, sum_choose_rev m i (by omega)]
    field_simp
  rw [e1]
  have hc := ceil_ge ((∑ j ∈ range (m + 1), (m - i).choose (m - j) * c j) * 2 ^ i) m
  rw [← hR i hi] at hc
  push_cast at hc
  have hp : (2 : ℝ) ^ m = 2 ^ (m - i) * 2 ^ i := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hp] at hc
  have hpos : (0 : ℝ) < 2 ^ i := by positivity
  have hpos2 : (0 : ℝ) < 2 ^ (m - i) := by positivity
  have : (∑ j ∈ range (m + 1), ((m - i).choose (m - j) : ℝ) * c j) ≤ cR i * 2 ^ (m - i) := by
    have h' : (∑ j ∈ range (m + 1), ((m - i).choose (m - j) : ℝ) * c j) * 2 ^ i ≤ (cR i * 2 ^ (m - i)) * 2 ^ i := by
      linarith [hc]
    exact le_of_mul_le_mul_right h' hpos
  rw [sub_le_sub_iff_right, div_le_iff₀ hpos2]
  exact this
end LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
