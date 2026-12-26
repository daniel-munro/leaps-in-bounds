import LeapsInBounds.Proofs.KissingNumber10Upper552.Imports
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
open Finset
def packF (V : ℕ) (f : ℕ → ℕ) (N : ℕ) : ℕ := ∑ φ ∈ range N, f φ * 2 ^ (φ * V)
def repC (x st c : ℕ) : ℕ := x * ((2 ^ (c * st) - 1) / (2 ^ st - 1))
theorem packF_succ (V : ℕ) (f : ℕ → ℕ) (N : ℕ) :
    packF V f (N + 1) = packF V f N + f N * 2 ^ (N * V) := by
  simp [packF, sum_range_succ]
theorem packF_add (V : ℕ) (f g : ℕ → ℕ) (N : ℕ) :
    packF V f N + packF V g N = packF V (fun φ => f φ + g φ) N := by
  simp [packF, ← sum_add_distrib, add_mul]
theorem packF_mul (V : ℕ) (c : ℕ) (f : ℕ → ℕ) (N : ℕ) :
    packF V f N * c = packF V (fun φ => f φ * c) N := by
  simp only [packF, sum_mul]
  refine sum_congr rfl fun φ _ => by ring
theorem packF_sum {ι : Type*} (V : ℕ) (s : Finset ι) (f : ι → ℕ → ℕ) (N : ℕ) :
    ∑ q ∈ s, packF V (f q) N = packF V (fun φ => ∑ q ∈ s, f q φ) N := by
  simp only [packF, sum_mul]
  exact sum_comm
theorem packF_congr (V : ℕ) {f g : ℕ → ℕ} (N : ℕ) (h : ∀ φ < N, f φ = g φ) :
    packF V f N = packF V g N :=
  sum_congr rfl fun φ hφ => by rw [h φ (mem_range.1 hφ)]
theorem packF_ext (V : ℕ) (f : ℕ → ℕ) {N N' : ℕ} (hN : N ≤ N') (h0 : ∀ φ, N ≤ φ → φ < N' → f φ = 0) :
    packF V f N' = packF V f N := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  unfold packF
  rw [sum_range_add]
  have : ∑ x ∈ range d, f (N + x) * 2 ^ ((N + x) * V) = 0 :=
    sum_eq_zero fun x hx => by rw [h0 _ (by omega) (by simp at hx; omega)]; simp
  rw [this, add_zero]
theorem packF_lt (V : ℕ) (f : ℕ → ℕ) (N : ℕ) (hf : ∀ φ < N, f φ < 2 ^ V) :
    packF V f N < 2 ^ (N * V) := by
  induction N with
  | zero => simp [packF]
  | succ N ih =>
    rw [packF_succ]
    have h1 := ih (fun φ hφ => hf φ (by omega))
    have h2 : f N ≤ 2 ^ V - 1 := by have := hf N (by omega); omega
    have h3 : f N * 2 ^ (N * V) ≤ (2 ^ V - 1) * 2 ^ (N * V) := Nat.mul_le_mul_right _ h2
    have h4 : (2 ^ V - 1) * 2 ^ (N * V) + 2 ^ (N * V) = 2 ^ ((N + 1) * V) := by
      have : 1 ≤ 2 ^ V := Nat.one_le_two_pow
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega)),
        ← pow_add, add_mul, one_mul, add_comm]
    omega
theorem geom_two_pow (st c : ℕ) :
    (2 ^ st - 1) * ∑ h ∈ range c, 2 ^ (h * st) = 2 ^ (c * st) - 1 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ 2 ^ (c * st) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ st := Nat.one_le_two_pow
    have h3 : 2 ^ ((c + 1) * st) = 2 ^ st * 2 ^ (c * st) := by rw [← pow_add]; ring_nf
    rw [h3, Nat.sub_mul, one_mul]
    have h4 : 2 ^ (c * st) ≤ 2 ^ st * 2 ^ (c * st) := Nat.le_mul_of_pos_left _ (by omega)
    omega
theorem repC_eq (x st c : ℕ) (hst : 0 < st) : repC x st c = ∑ h ∈ range c, x * 2 ^ (h * st) := by
  unfold repC
  have hpos : 0 < 2 ^ st - 1 := by
    have : 2 ≤ 2 ^ st := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ st := Nat.pow_le_pow_right (by norm_num) hst
    omega
  rw [← geom_two_pow st c, Nat.mul_div_cancel_left _ hpos, mul_sum]
theorem repC_packF (V c N : ℕ) (hV : 0 < V) : repC c V N = packF V (fun _ => c) N := by
  rw [repC_eq _ _ _ hV]; rfl
theorem land_split {k a b A B : ℕ} (hA : A < 2 ^ k) (hB : B < 2 ^ k) :
    (2 ^ k * a + A) &&& (2 ^ k * b + B) = 2 ^ k * (a &&& b) + (A &&& B) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land, Nat.testBit_two_pow_mul_add _ hA, Nat.testBit_two_pow_mul_add _ hB,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hB)]
  split_ifs <;> simp [Nat.testBit_land]
theorem packF_and (V : ℕ) (f g : ℕ → ℕ) (N : ℕ) (hf : ∀ φ < N, f φ < 2 ^ V)
    (hg : ∀ φ < N, g φ < 2 ^ V) :
    packF V f N &&& packF V g N = packF V (fun φ => f φ &&& g φ) N := by
  induction N with
  | zero => simp [packF]
  | succ N ih =>
    have hf' : ∀ φ < N, f φ < 2 ^ V := fun φ hφ => hf φ (by omega)
    have hg' : ∀ φ < N, g φ < 2 ^ V := fun φ hφ => hg φ (by omega)
    rw [packF_succ, packF_succ, packF_succ, add_comm (packF V f N), add_comm (packF V g N),
      add_comm (packF V _ N), mul_comm (f N), mul_comm (g N), mul_comm (f N &&& g N),
      land_split (packF_lt V f N hf') (packF_lt V g N hg'), ih hf' hg']
theorem land_mask_field (V x : ℕ) (b : Bool) (hx : x < 2 ^ V) :
    x &&& (if b then 2 ^ V - 1 else 0) = if b then x else 0 := by
  cases b
  · simp
  · simp [Nat.and_two_pow_sub_one_of_lt_two_pow hx]
theorem packF_valid (V B : ℕ) (f : ℕ → ℕ) (N : ℕ) (hB : B ≤ V) (hf : ∀ φ < N, f φ < 2 ^ V)
    (h : (packF V f N &&& packF V (fun _ => 2 ^ B - 1) N) = packF V f N) :
    ∀ φ < N, f φ < 2 ^ B := by
  have hm : ∀ φ < N, (fun _ => 2 ^ B - 1) φ < 2 ^ V := fun φ _ => by
    have : 2 ^ B ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) hB
    have : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    show 2 ^ B - 1 < 2 ^ V
    omega
  rw [packF_and V _ _ N hf hm] at h
  simp only [Nat.and_two_pow_sub_one_eq_mod] at h
  unfold packF at h
  have hle : ∀ φ ∈ range N, f φ % 2 ^ B * 2 ^ (φ * V) ≤ f φ * 2 ^ (φ * V) :=
    fun φ _ => Nat.mul_le_mul_right _ (Nat.mod_le _ _)
  have := (sum_eq_sum_iff_of_le hle).1 h
  intro φ hφ
  have h1 := this φ (mem_range.2 hφ)
  have h2 : f φ % 2 ^ B = f φ := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h1
  rw [← h2]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem packF_eq_zero (V : ℕ) (f : ℕ → ℕ) (N : ℕ) (h : packF V f N = 0) : ∀ φ < N, f φ = 0 := by
  intro φ hφ
  unfold packF at h
  have := (sum_eq_zero_iff.1 h) φ (mem_range.2 hφ)
  simpa [Nat.two_pow_pos] using this
def resc (m LOWM Y : ℕ) : ℕ := (Y + LOWM - ((Y + LOWM) &&& LOWM)) >>> m
theorem resc_spec (V m N : ℕ) (y : ℕ → ℕ) (hm : m ≤ V) (hy : ∀ φ < N, y φ + (2 ^ m - 1) < 2 ^ V) :
    resc m (packF V (fun _ => 2 ^ m - 1) N) (packF V y N) =
      packF V (fun φ => (y φ + (2 ^ m - 1)) / 2 ^ m) N := by
  unfold resc
  rw [packF_add]
  have hc : ∀ φ < N, (fun _ => 2 ^ m - 1) φ < 2 ^ V := fun φ hφ => by
    have := hy φ hφ; simp only; omega
  rw [packF_and V _ _ N hy hc]
  simp only [Nat.and_two_pow_sub_one_eq_mod]
  have hsub : packF V (fun φ => y φ + (2 ^ m - 1)) N - packF V (fun φ => (y φ + (2 ^ m - 1)) % 2 ^ m) N
      = packF V (fun φ => (y φ + (2 ^ m - 1)) / 2 ^ m) N * 2 ^ m := by
    rw [packF_mul]
    unfold packF
    rw [← sum_tsub_distrib]
    · refine sum_congr rfl fun φ _ => ?_
      dsimp only
      rw [← Nat.sub_mul]
      congr 1
      have := Nat.div_add_mod (y φ + (2 ^ m - 1)) (2 ^ m)
      rw [mul_comm] at this
      omega
    · intro φ _
      exact Nat.mul_le_mul_right _ (Nat.mod_le _ _)
  rw [hsub, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
theorem packF_shl (V : ℕ) (f : ℕ → ℕ) (N t N' : ℕ) (hN : N + t ≤ N') :
    packF V f N * 2 ^ (t * V) =
      packF V (fun φ => if t ≤ φ ∧ φ - t < N then f (φ - t) else 0) N' := by
  have e1 : packF V (fun φ => if t ≤ φ ∧ φ - t < N then f (φ - t) else 0) N' =
      packF V (fun φ => if t ≤ φ ∧ φ - t < N then f (φ - t) else 0) (t + N) := by
    apply packF_ext _ _ (by omega)
    intro φ h1 _
    rw [if_neg (by omega)]
  rw [e1]
  unfold packF
  rw [sum_range_add]
  have z : ∑ x ∈ range t, (if t ≤ x ∧ x - t < N then f (x - t) else 0) * 2 ^ (x * V) = 0 :=
    sum_eq_zero fun x hx => by simp at hx; rw [if_neg (by omega)]; simp
  rw [z, zero_add, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  simp at hx
  dsimp only
  rw [if_pos (by omega)]
  have : t + x - t = x := by omega
  rw [this, mul_assoc, ← pow_add]
  congr 2
  ring
theorem packF_shr (V : ℕ) (f : ℕ → ℕ) (N t : ℕ) (ht : t ≤ N) (h0 : ∀ φ < t, f φ = 0) :
    packF V f N >>> (t * V) = packF V (fun ψ => f (ψ + t)) (N - t) := by
  have e : packF V f N = 2 ^ (t * V) * packF V (fun ψ => f (ψ + t)) (N - t) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    unfold packF
    rw [sum_range_add, mul_sum]
    have z : ∑ x ∈ range t, f x * 2 ^ (x * V) = 0 :=
      sum_eq_zero fun x hx => by simp at hx; rw [h0 x hx]; simp
    rw [z, zero_add, show t + d - t = d by omega]
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    rw [add_comm x t, add_mul, pow_add]; ring
  rw [e, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
theorem sum_range_mul' {M : Type*} [AddCommMonoid M] (a b : ℕ) (g : ℕ → M) :
    ∑ φ ∈ range (a * b), g φ = ∑ i ∈ range a, ∑ k ∈ range b, g (i * b + k) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
theorem sum_range_digits {M : Type*} [AddCommMonoid M] (H n S : ℕ) (g : ℕ → M) :
    ∑ φ ∈ range (H * n * S), g φ =
      ∑ h ∈ range H, ∑ ι ∈ range n, ∑ l ∈ range S, g (h * (n * S) + ι * S + l) := by
  rw [mul_assoc, sum_range_mul']
  refine sum_congr rfl fun h _ => ?_
  rw [sum_range_mul']
  refine sum_congr rfl fun ι _ => ?_
  refine sum_congr rfl fun l _ => ?_
  rw [add_assoc]
theorem digit_l {n S h ι l : ℕ} (hl : l < S) : (h * (n * S) + ι * S + l) % S = l := by
  have : h * (n * S) + ι * S + l = l + S * (h * n + ι) := by ring
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
theorem digit_div {n S h ι l : ℕ} (hl : l < S) : (h * (n * S) + ι * S + l) / S = h * n + ι := by
  have hS : 0 < S := by omega
  have : h * (n * S) + ι * S + l = l + S * (h * n + ι) := by ring
  rw [this, Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt hl, zero_add]
theorem digit_ι {n S h ι l : ℕ} (hι : ι < n) (hl : l < S) :
    (h * (n * S) + ι * S + l) / S % n = ι := by
  rw [digit_div hl, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hι]
theorem digit_lt {H n S h ι l : ℕ} (hh : h < H) (hι : ι < n) (hl : l < S) :
    h * (n * S) + ι * S + l < H * n * S := by
  have h1 : ι * S + l < n * S := by
    calc ι * S + l < ι * S + S := by omega
      _ = (ι + 1) * S := by ring
      _ ≤ n * S := Nat.mul_le_mul_right _ hι
  have h2 : (h + 1) * (n * S) ≤ H * (n * S) := Nat.mul_le_mul_right _ hh
  calc h * (n * S) + ι * S + l < h * (n * S) + n * S := by omega
    _ = (h + 1) * (n * S) := by ring
    _ ≤ H * n * S := by rw [mul_assoc]; exact h2
theorem digit_exists {H n S φ : ℕ} (hφ : φ < H * n * S) :
    ∃ h ι l, h < H ∧ ι < n ∧ l < S ∧ φ = h * (n * S) + ι * S + l := by
  have hS : 0 < S := by
    rcases Nat.eq_zero_or_pos S with h | h
    · subst h; simp at hφ
    · exact h
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hφ
    · exact h
  refine ⟨φ / S / n, φ / S % n, φ % S, ?_, Nat.mod_lt _ hn, Nat.mod_lt _ hS, ?_⟩
  · rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hS hn)]
    calc φ < H * n * S := hφ
      _ = H * (S * n) := by ring
  · have e1 := Nat.div_add_mod φ S
    have e2 := Nat.div_add_mod (φ / S) n
    calc φ = S * (n * (φ / S / n) + φ / S % n) + φ % S := by rw [e2, e1]
      _ = φ / S / n * (n * S) + φ / S % n * S + φ % S := by ring
end LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
