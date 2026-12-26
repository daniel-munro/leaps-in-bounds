import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.Pack
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
open Finset
def dcl (SV m Msk MskM : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, L, R => (L, R)
  | k+1, r, X, L, R =>
    dcl SV m Msk MskM k (r+1) (X + (X <<< SV))
      (L + ((X &&& (Msk <<< (r*SV))) <<< (m - r)))
      (R + (((X &&& MskM) >>> (r*SV)) <<< (m - r)))
def mask0 (V S n H : ℕ) : ℕ := repC (2 ^ (S * V) - 1) (n * S * V) H
def splitG (V S m H X : ℕ) : ℕ × ℕ :=
  match dcl (S * V) m (mask0 V S (m+1) H) (mask0 V S (m+1) H <<< (m * (S * V))) (m + 1) 0 X 0 0 with
  | (L, R) => (resc m (repC (2 ^ m - 1) V (H * (m+1) * S)) L,
               resc m (repC (2 ^ m - 1) V (H * (m+1) * S)) R)
theorem dcl_eq (SV m Msk MskM : ℕ) : ∀ k r X L R, dcl SV m Msk MskM k r X L R =
    (L + ∑ q ∈ range k, ((X * (1 + 2 ^ SV) ^ q &&& (Msk <<< ((r + q) * SV))) <<< (m - (r + q))),
     R + ∑ q ∈ range k, (((X * (1 + 2 ^ SV) ^ q &&& MskM) >>> ((r + q) * SV)) <<< (m - (r + q))))
  | 0, r, X, L, R => by simp [dcl]
  | k+1, r, X, L, R => by
    rw [dcl, dcl_eq SV m Msk MskM k (r+1)]
    have hx : ∀ q, (X + (X <<< SV)) * (1 + 2 ^ SV) ^ q = X * (1 + 2 ^ SV) ^ (q + 1) := by
      intro q; rw [Nat.shiftLeft_eq]; ring
    have he : ∀ q, r + 1 + q = r + (q + 1) := by intro q; omega
    simp only [hx, he]
    rw [sum_range_succ' _ k, sum_range_succ' _ k]
    simp only [pow_zero, mul_one, add_zero, Prod.mk.injEq]
    constructor <;> ring
theorem land_mask_prop (V x : ℕ) (p : Prop) [Decidable p] (hx : x < 2 ^ V) :
    x &&& (if p then 2 ^ V - 1 else 0) = if p then x else 0 := by
  by_cases hp : p
  · simp [hp, Nat.and_two_pow_sub_one_of_lt_two_pow hx]
  · simp [hp]
def maskF (V S n N q φ : ℕ) : ℕ := if φ < N ∧ φ / S % n = q then 2 ^ V - 1 else 0
theorem maskF_lt (V S n N q φ : ℕ) : maskF V S n N q φ < 2 ^ V := by
  unfold maskF; split_ifs
  · have : 1 ≤ 2 ^ V := Nat.one_le_two_pow
    omega
  · exact Nat.two_pow_pos _
theorem pow_two_sub_one_eq_sum (V S : ℕ) : 2 ^ (S * V) - 1 = ∑ l ∈ range S, (2 ^ V - 1) * 2 ^ (l * V) := by
  rw [← mul_sum, geom_two_pow]
theorem mask_shl (V S n H q N' : ℕ) (hV : 0 < V) (hS : 0 < S) (hq : q < n) (hN' : H * n * S ≤ N') :
    mask0 V S n H <<< (q * (S * V)) = packF V (maskF V S n (H * n * S) q) N' := by
  have hn : 0 < n := by omega
  rw [packF_ext V _ hN' (fun φ h1 _ => by unfold maskF; rw [if_neg (by omega)])]
  unfold mask0 packF
  rw [repC_eq _ _ _ (by positivity), Nat.shiftLeft_eq, sum_range_digits, sum_mul]
  refine sum_congr rfl fun h hh => ?_
  rw [pow_two_sub_one_eq_sum, sum_mul, sum_mul, sum_comm]
  refine sum_congr rfl fun l hl => ?_
  simp only [mem_range] at hh hl
  have : ∀ ι ∈ range n, maskF V S n (H * n * S) q (h * (n * S) + ι * S + l) * 2 ^ ((h * (n * S) + ι * S + l) * V)
      = if ι = q then (2 ^ V - 1) * 2 ^ ((h * (n * S) + q * S + l) * V) else 0 := by
    intro ι hι
    simp only [mem_range] at hι
    unfold maskF
    rw [digit_ι hι hl]
    by_cases hιq : ι = q
    · subst hιq; rw [if_pos ⟨digit_lt hh hι hl, rfl⟩, if_pos rfl]
    · rw [if_neg (fun h' => hιq h'.2), if_neg hιq, zero_mul]
  rw [sum_congr rfl this, sum_ite_eq' (range n) q, if_pos (mem_range.2 hq), mul_assoc, mul_assoc,
    ← pow_add, ← pow_add]
  congr 2
  ring
def Gf (S N : ℕ) (f : ℕ → ℕ) (q φ : ℕ) : ℕ :=
  ∑ p ∈ range (q + 1), q.choose p * (if p * S ≤ φ ∧ φ - p * S < N then f (φ - p * S) else 0)
theorem xq_eq (V S N N' m q : ℕ) (f : ℕ → ℕ) (hq : q ≤ m) (hN : N + m * S ≤ N') :
    packF V f N * (1 + 2 ^ (S * V)) ^ q = packF V (Gf S N f q) N' := by
  rw [add_comm 1, add_pow, mul_sum]
  simp only [Nat.cast_id]
  have : ∀ p ∈ range (q + 1), packF V f N * ((2 ^ (S * V)) ^ p * 1 ^ (q - p) * (q.choose p)) =
      packF V (fun φ => q.choose p * (if p * S ≤ φ ∧ φ - p * S < N then f (φ - p * S) else 0)) N' := by
    intro p hp
    simp only [mem_range] at hp
    have hpm : p * S ≤ m * S := Nat.mul_le_mul_right _ (by omega)
    rw [one_pow, mul_one, ← pow_mul, ← mul_assoc, show S * V * p = (p * S) * V by ring,
      packF_shl V f N (p * S) N' (by omega), packF_mul]
    exact packF_congr _ _ fun φ _ => by ring
  rw [sum_congr rfl this, packF_sum]
  rfl
theorem Gf_le (S N B : ℕ) (f : ℕ → ℕ) (hf : ∀ φ < N, f φ < 2 ^ B) (q φ : ℕ) :
    Gf S N f q φ ≤ 2 ^ q * (2 ^ B - 1) := by
  unfold Gf
  calc ∑ p ∈ range (q + 1), q.choose p * (if p * S ≤ φ ∧ φ - p * S < N then f (φ - p * S) else 0)
      ≤ ∑ p ∈ range (q + 1), q.choose p * (2 ^ B - 1) := by
        refine sum_le_sum fun p _ => Nat.mul_le_mul_left _ ?_
        split_ifs with h
        · have := hf _ h.2; omega
        · exact Nat.zero_le _
    _ = 2 ^ q * (2 ^ B - 1) := by rw [← sum_mul, Nat.sum_range_choose]
theorem two_pow_mul_lt {q B V : ℕ} (h : q + B ≤ V) : 2 ^ q * (2 ^ B - 1) < 2 ^ V := by
  have h1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have h2 : 2 ^ q * 2 ^ B ≤ 2 ^ V := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) h
  have h3 : 0 < 2 ^ q := Nat.two_pow_pos _
  have h4 : 2 ^ q ≤ 2 ^ q * 2 ^ B := Nat.le_mul_of_pos_right _ (by omega)
  have : 2 ^ q * (2 ^ B - 1) = 2 ^ q * 2 ^ B - 2 ^ q := by rw [Nat.mul_sub, mul_one]
  omega
theorem Gf_digits (S N n H : ℕ) (f : ℕ → ℕ) (hN : N = H * n * S) {h ι' l q : ℕ} (hh : h < H)
    (hι : ι' < n) (hl : l < S) (hq : q ≤ ι') :
    Gf S N f q (h * (n * S) + ι' * S + l) =
      ∑ p ∈ range (q + 1), q.choose p * f (h * (n * S) + (ι' - p) * S + l) := by
  unfold Gf
  refine sum_congr rfl fun p hp => ?_
  simp only [mem_range] at hp
  have e : (ι' - p) * S + p * S = ι' * S := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have h1 : p * S ≤ h * (n * S) + ι' * S + l := by
    have : p * S ≤ ι' * S := Nat.mul_le_mul_right _ (by omega)
    omega
  have h2 : h * (n * S) + ι' * S + l - p * S = h * (n * S) + (ι' - p) * S + l := by omega
  rw [if_pos ⟨h1, by rw [h2, hN]; exact digit_lt hh (by omega) hl⟩, h2]
theorem sum_choose_reflect_L (ι n : ℕ) (hι : ι < n) (F : ℕ → ℕ) :
    ∑ p ∈ range (ι + 1), ι.choose p * F (ι - p) = ∑ j ∈ range n, ι.choose j * F j := by
  rw [← sum_range_reflect]
  have : ∀ j ∈ range (ι + 1), ι.choose (ι + 1 - 1 - j) * F (ι - (ι + 1 - 1 - j)) = ι.choose j * F j := by
    intro j hj; simp only [mem_range] at hj
    rw [show ι + 1 - 1 - j = ι - j by omega, Nat.choose_symm (by omega), show ι - (ι - j) = j by omega]
  rw [sum_congr rfl this]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hι
  have e : ∑ j ∈ range (ι + d + 1), ι.choose j * F j = ∑ j ∈ range (ι + 1), ι.choose j * F j := by
    rw [show ι + d + 1 = (ι + 1) + d by ring, sum_range_add]
    have : ∑ x ∈ range d, ι.choose (ι + 1 + x) * F (ι + 1 + x) = 0 :=
      sum_eq_zero fun x _ => by rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    rw [this, add_zero]
  rw [e]
theorem sum_choose_reflect_R (q m : ℕ) (hq : q ≤ m) (F : ℕ → ℕ) :
    ∑ p ∈ range (q + 1), q.choose p * F (m - p) = ∑ j ∈ range (m + 1), q.choose (m - j) * F j := by
  have ext : ∑ p ∈ range (q + 1), q.choose p * F (m - p) = ∑ p ∈ range (m + 1), q.choose p * F (m - p) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
    symm
    rw [show q + d + 1 = (q + 1) + d by ring, sum_range_add]
    have : ∑ x ∈ range d, q.choose (q + 1 + x) * F (q + d - (q + 1 + x)) = 0 :=
      sum_eq_zero fun x _ => by rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    rw [this, add_zero]
  rw [ext, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hj
  rw [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega]
theorem splitG_spec (V S m H B : ℕ) (f : ℕ → ℕ) (hV : 0 < V) (hS : 0 < S) (hB : B + m ≤ V)
    (hf : ∀ φ < H * (m+1) * S, f φ < 2 ^ B) :
    ∃ fL fR : ℕ → ℕ, splitG V S m H (packF V f (H * (m+1) * S)) =
        (packF V fL (H * (m+1) * S), packF V fR (H * (m+1) * S)) ∧
      (∀ φ < H * (m+1) * S, fL φ < 2 ^ B) ∧ (∀ φ < H * (m+1) * S, fR φ < 2 ^ B) ∧
      ∀ h ι l, h < H → ι < m + 1 → l < S →
        fL (h * ((m+1) * S) + ι * S + l) =
          ((∑ j ∈ range (m+1), ι.choose j * f (h * ((m+1) * S) + j * S + l)) * 2 ^ (m - ι) + (2 ^ m - 1)) / 2 ^ m ∧
        fR (h * ((m+1) * S) + ι * S + l) =
          ((∑ j ∈ range (m+1), (m - ι).choose (m - j) * f (h * ((m+1) * S) + j * S + l)) * 2 ^ ι + (2 ^ m - 1)) / 2 ^ m := by
  set n := m + 1 with hn
  set N := H * n * S with hNdef
  set N' := N + m * S with hN'
  have hNN' : N ≤ N' := by omega
  have hGlt : ∀ q ≤ m, ∀ φ, Gf S N f q φ < 2 ^ V := fun q hq φ =>
    lt_of_le_of_lt (Gf_le S N B f hf q φ) (two_pow_mul_lt (by omega))
  have hd := dcl_eq (S * V) m (mask0 V S n H) (mask0 V S n H <<< (m * (S * V))) n 0 (packF V f N) 0 0
  simp only [zero_add] at hd
  have hLterm : ∀ q ∈ range n, (packF V f N * (1 + 2 ^ (S * V)) ^ q &&& (mask0 V S n H <<< (q * (S * V)))) <<< (m - q)
      = packF V (fun φ => (if φ < N ∧ φ / S % n = q then Gf S N f q φ else 0) * 2 ^ (m - q)) N' := by
    intro q hq
    simp only [mem_range] at hq
    rw [xq_eq V S N N' m q f (by omega) le_rfl, mask_shl V S n H q N' hV hS hq hNN',
      packF_and V _ _ N' (fun φ _ => hGlt q (by omega) φ) (fun φ _ => maskF_lt V S n N q φ),
      Nat.shiftLeft_eq, packF_mul]
    refine packF_congr _ _ fun φ _ => ?_
    unfold maskF
    rw [land_mask_prop V _ _ (hGlt q (by omega) φ)]
  have hRterm : ∀ q ∈ range n, ((packF V f N * (1 + 2 ^ (S * V)) ^ q &&& (mask0 V S n H <<< (m * (S * V)))) >>> (q * (S * V))) <<< (m - q)
      = packF V (fun ψ => (if ψ + q * S < N ∧ (ψ + q * S) / S % n = m then Gf S N f q (ψ + q * S) else 0) * 2 ^ (m - q)) N' := by
    intro q hq
    simp only [mem_range] at hq
    rw [xq_eq V S N N' m q f (by omega) le_rfl, mask_shl V S n H m N' hV hS (by omega) hNN',
      packF_and V _ _ N' (fun φ _ => hGlt q (by omega) φ) (fun φ _ => maskF_lt V S n N m φ),
      show q * (S * V) = (q * S) * V by ring]
    rw [packF_shr V _ N' (q * S) (by have : q * S ≤ m * S := Nat.mul_le_mul_right _ (by omega); omega)]
    · rw [Nat.shiftLeft_eq, packF_mul]
      rw [packF_ext V _ (show N' - q * S ≤ N' by omega)]
      · refine packF_congr _ _ fun ψ _ => ?_
        unfold maskF
        rw [land_mask_prop V _ _ (hGlt q (by omega) _)]
      · intro ψ h1 _
        rw [if_neg (by omega), zero_mul]
    · intro φ hφ
      unfold maskF
      rw [land_mask_prop V _ _ (hGlt q (by omega) _), if_neg]
      rintro ⟨_, h2⟩
      have a1 : φ / S * S ≤ φ := Nat.div_mul_le_self φ S
      have a2 : φ / S % n * S ≤ φ / S * S := Nat.mul_le_mul_right _ (Nat.mod_le _ _)
      rw [h2] at a2
      have a3 : q * S ≤ m * S := Nat.mul_le_mul_right _ (by omega)
      omega
  set yL : ℕ → ℕ := fun φ => ∑ q ∈ range n, (if φ < N ∧ φ / S % n = q then Gf S N f q φ else 0) * 2 ^ (m - q)
    with hyL
  set yR : ℕ → ℕ := fun ψ => ∑ q ∈ range n,
      (if ψ + q * S < N ∧ (ψ + q * S) / S % n = m then Gf S N f q (ψ + q * S) else 0) * 2 ^ (m - q) with hyR
  have hyLd : ∀ h ι l, h < H → ι < n → l < S → yL (h * (n * S) + ι * S + l) =
      (∑ j ∈ range n, ι.choose j * f (h * (n * S) + j * S + l)) * 2 ^ (m - ι) := by
    intro h ι l hh hι hl
    simp only [hyL]
    have : ∀ q ∈ range n, (if h * (n * S) + ι * S + l < N ∧ (h * (n * S) + ι * S + l) / S % n = q then
        Gf S N f q (h * (n * S) + ι * S + l) else 0) * 2 ^ (m - q) =
        if ι = q then Gf S N f q (h * (n * S) + ι * S + l) * 2 ^ (m - q) else 0 := by
      intro q _
      rw [digit_ι hι hl]
      by_cases hq : ι = q
      · rw [if_pos ⟨digit_lt hh hι hl, hq⟩, if_pos hq]
      · rw [if_neg (fun h' => hq h'.2), if_neg hq, zero_mul]
    rw [sum_congr rfl this, sum_ite_eq (range n) ι, if_pos (mem_range.2 hι),
      Gf_digits S N n H f hNdef hh hι hl le_rfl]
    congr 1
    exact sum_choose_reflect_L ι n hι (fun j => f (h * (n * S) + j * S + l))
  have hyRd : ∀ h ι l, h < H → ι < n → l < S → yR (h * (n * S) + ι * S + l) =
      (∑ j ∈ range n, (m - ι).choose (m - j) * f (h * (n * S) + j * S + l)) * 2 ^ ι := by
    intro h ι l hh hι hl
    simp only [hyR]
    have : ∀ q ∈ range n, (if h * (n * S) + ι * S + l + q * S < N ∧ (h * (n * S) + ι * S + l + q * S) / S % n = m
        then Gf S N f q (h * (n * S) + ι * S + l + q * S) else 0) * 2 ^ (m - q) =
        if m - ι = q then Gf S N f q (h * (n * S) + m * S + l) * 2 ^ ι else 0 := by
      intro q hq
      simp only [mem_range] at hq
      by_cases hqe : m - ι = q
      · subst hqe
        have e : h * (n * S) + ι * S + l + (m - ι) * S = h * (n * S) + m * S + l := by
          have : ι * S + (m - ι) * S = m * S := by rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
          omega
        rw [e, if_pos ⟨digit_lt hh (by omega) hl, digit_ι (by omega) hl⟩, if_pos rfl,
          show m - (m - ι) = ι by omega]
      · rw [if_neg hqe, if_neg, zero_mul]
        rintro ⟨_, h2⟩
        have hd : (h * (n * S) + ι * S + l + q * S) / S = h * n + (ι + q) := by
          have : h * (n * S) + ι * S + l + q * S = h * (n * S) + (ι + q) * S + l := by ring
          rw [this, digit_div hl]
        rw [hd, Nat.add_comm, Nat.add_mul_mod_self_right] at h2
        by_cases hlt : ι + q < n
        · rw [Nat.mod_eq_of_lt hlt] at h2; omega
        · have : (ι + q) % n = ι + q - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
    rw [sum_congr rfl this, sum_ite_eq (range n) (m - ι), if_pos (mem_range.2 (by omega)),
      Gf_digits S N n H f hNdef hh (by omega) hl (by omega)]
    congr 1
    exact sum_choose_reflect_R (m - ι) m (by omega) (fun j => f (h * (n * S) + j * S + l))
  have hyb : ∀ y : ℕ → ℕ, (∀ h ι l, h < H → ι < n → l < S → y (h * (n * S) + ι * S + l) ≤ 2 ^ m * (2 ^ B - 1)) →
      ∀ φ < N, y φ ≤ 2 ^ m * (2 ^ B - 1) := by
    intro y hy φ hφ
    obtain ⟨h, ι, l, hh, hι, hl, rfl⟩ := digit_exists hφ
    exact hy h ι l hh hι hl
  have hsumle : ∀ (w : ℕ → ℕ) (h l : ℕ), h < H → l < S →
      ∑ j ∈ range n, w j * f (h * (n * S) + j * S + l) ≤ (∑ j ∈ range n, w j) * (2 ^ B - 1) := by
    intro w h l hh hl
    rw [sum_mul]
    refine sum_le_sum fun j hj => Nat.mul_le_mul_left _ ?_
    have := hf _ (digit_lt hh (mem_range.1 hj) hl); omega
  have hyLb : ∀ φ < N, yL φ ≤ 2 ^ m * (2 ^ B - 1) := hyb yL fun h ι l hh hι hl => by
    rw [hyLd h ι l hh hι hl]
    have h1 := hsumle (fun j => ι.choose j) h l hh hl
    have h2 : ∑ j ∈ range n, ι.choose j = 2 ^ ι := by
      have h2 := sum_choose_reflect_L ι n hι (fun _ => 1)
      simp only [mul_one] at h2
      rw [← h2, Nat.sum_range_choose]
    rw [h2] at h1
    calc (∑ j ∈ range n, ι.choose j * f (h * (n * S) + j * S + l)) * 2 ^ (m - ι)
        ≤ 2 ^ ι * (2 ^ B - 1) * 2 ^ (m - ι) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ m * (2 ^ B - 1) := by
        rw [mul_comm (2 ^ ι), mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega), mul_comm]
  have hyRb : ∀ φ < N, yR φ ≤ 2 ^ m * (2 ^ B - 1) := hyb yR fun h ι l hh hι hl => by
    rw [hyRd h ι l hh hι hl]
    have h1 := hsumle (fun j => (m - ι).choose (m - j)) h l hh hl
    have h2 : ∑ j ∈ range n, (m - ι).choose (m - j) = 2 ^ (m - ι) := by
      have h2 := sum_choose_reflect_R (m - ι) m (by omega) (fun _ => 1)
      simp only [mul_one] at h2
      rw [← h2, Nat.sum_range_choose]
    rw [h2] at h1
    calc (∑ j ∈ range n, (m - ι).choose (m - j) * f (h * (n * S) + j * S + l)) * 2 ^ ι
        ≤ 2 ^ (m - ι) * (2 ^ B - 1) * 2 ^ ι := Nat.mul_le_mul_right _ h1
      _ = 2 ^ m * (2 ^ B - 1) := by
        rw [mul_comm (2 ^ (m - ι)), mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega), mul_comm]
  have hy1 : ∀ y : ℕ → ℕ, (∀ φ < N, y φ ≤ 2 ^ m * (2 ^ B - 1)) → ∀ φ < N, y φ + (2 ^ m - 1) < 2 ^ V := by
    intro y hy φ hφ
    have := hy φ hφ
    have h1 : 2 ^ m * 2 ^ B ≤ 2 ^ V := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    have h3 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have : 2 ^ m * (2 ^ B - 1) = 2 ^ m * 2 ^ B - 2 ^ m := by rw [Nat.mul_sub, mul_one]
    have h4 : 2 ^ m ≤ 2 ^ m * 2 ^ B := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hy2 : ∀ y : ℕ → ℕ, (∀ φ < N, y φ ≤ 2 ^ m * (2 ^ B - 1)) → ∀ φ < N, (y φ + (2 ^ m - 1)) / 2 ^ m < 2 ^ B := by
    intro y hy φ hφ
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    have := hy φ hφ
    have h2 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    have h3 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have : 2 ^ m * (2 ^ B - 1) = 2 ^ B * 2 ^ m - 2 ^ m := by rw [Nat.mul_sub, mul_one, mul_comm]
    have h4 : 2 ^ m ≤ 2 ^ B * 2 ^ m := Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine ⟨fun φ => (yL φ + (2 ^ m - 1)) / 2 ^ m, fun φ => (yR φ + (2 ^ m - 1)) / 2 ^ m, ?_,
    hy2 yL hyLb, hy2 yR hyRb, fun h ι l hh hι hl => ⟨?_, ?_⟩⟩
  · unfold splitG
    rw [hd]
    simp only []
    rw [sum_congr rfl hLterm, sum_congr rfl hRterm, packF_sum, packF_sum]
    have eL : packF V (fun φ => ∑ q ∈ range n, (if φ < N ∧ φ / S % n = q then Gf S N f q φ else 0) * 2 ^ (m - q)) N'
        = packF V yL N := by
      rw [packF_ext V _ hNN']
      intro φ h1 _
      refine sum_eq_zero fun q _ => ?_
      rw [if_neg (by omega), zero_mul]
    have eR : packF V (fun ψ => ∑ q ∈ range n, (if ψ + q * S < N ∧ (ψ + q * S) / S % n = m then
        Gf S N f q (ψ + q * S) else 0) * 2 ^ (m - q)) N' = packF V yR N := by
      rw [packF_ext V _ hNN']
      intro φ h1 _
      refine sum_eq_zero fun q _ => ?_
      rw [if_neg (by omega), zero_mul]
    rw [eL, eR, repC_packF _ _ _ hV, resc_spec V m N yL (by omega) (hy1 yL hyLb),
      resc_spec V m N yR (by omega) (hy1 yR hyRb)]
  · show (yL _ + (2 ^ m - 1)) / 2 ^ m = _
    rw [hyLd h ι l hh hι hl]
  · show (yR _ + (2 ^ m - 1)) / 2 ^ m = _
    rw [hyRd h ι l hh hι hl]
end LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
