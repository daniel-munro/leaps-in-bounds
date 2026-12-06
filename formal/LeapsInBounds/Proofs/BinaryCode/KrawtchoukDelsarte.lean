module

public import LeapsInBounds.Proofs.BinaryCode.PlotkinJohnson
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Integral-Free Krawtchouk Positivity, Restricted Johnson, and Delsarte Certificates

Proves from first principles in pure-kernel `Lean 4` (`0 sorry`, `0 native_decide`,
zero warnings):
1. `exists_evenDist_code_eq_card`: every `(n + 1, 2 * e)` binary code (`1 ≤ e`) admits
   an equinumerous `(n + 1, 2 * e)` binary code whose pairwise distances are all even.
2. `sum_walshChar_sq_eq_krawtchouk` & `sum_krawtchouk_pairs_nonneg`: integral-free
   proof over `ℤ` (via induction on arbitrary `Finset`s) that
   `0 ≤ ∑ S ∈ powersetCard t univ, (∑ x ∈ C, walshChar S x)^2`
   `  = ∑ x ∈ C, ∑ y ∈ C, krawtchouk n t (hammingDist x y)`.
3. Constant-weight Restricted Johnson bounds (`CWUpperBound`: `cw_zero`, `cw_sub_half`,
   `cw_compl`, `cw_johnson_one`) and high-weight complement cap (`card_high_dist_le_one`).
4. `upperBound_delsarte_cw_even`: unified pure-kernel integer dual certificate verifier
   for `UpperBound (n + 1) (2 * e) k`.
-/

@[expose] public section

namespace LeapsInBounds.BinaryCode

open scoped BigOperators

/-! ## 1. Even-Weight Normalization for Even Minimum Distance -/

def bitWeight {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  ∑ i : Fin n, (x i).val

def extendParity {n : ℕ} (u : Fin n → Fin 2) : Fin (n + 1) → Fin 2 :=
  Fin.cases (if bitWeight u % 2 = 0 then 0 else 1) u

lemma tailWord_extendParity {n : ℕ} (u : Fin n → Fin 2) :
    tailWord (extendParity u) = u := by
  funext j
  simp [tailWord, extendParity]

lemma extendParity_injective {n : ℕ} :
    Function.Injective (@extendParity n) := by
  intro u v h
  have ht := congr_arg tailWord h
  rwa [tailWord_extendParity, tailWord_extendParity] at ht

lemma bitWeight_extendParity_mod_two {n : ℕ} (u : Fin n → Fin 2) :
    bitWeight (extendParity u) % 2 = 0 := by
  unfold bitWeight
  rw [Fin.sum_univ_succ]
  have htail : (∑ i : Fin n, (extendParity u i.succ).val) = bitWeight u := rfl
  rw [htail]
  have h0 : (extendParity u 0).val = bitWeight u % 2 := by
    simp only [extendParity, Fin.cases_zero]
    by_cases hp : bitWeight u % 2 = 0
    · simp [hp]
    · have hp1 : bitWeight u % 2 = 1 := by omega
      simp [hp1]
  rw [h0]
  omega

lemma hammingDist_mod_two_eq {n : ℕ} (x y : Fin n → Fin 2) :
    hammingDist x y % 2 = (bitWeight x + bitWeight y) % 2 := by
  rw [hammingDist_eq_sum_diffBit]
  unfold bitWeight diffBit
  have hpoint : ∀ i : Fin n,
      (if x i ≠ y i then 1 else 0) + 2 * ((x i).val * (y i).val) =
        (x i).val + (y i).val := by
    intro i
    rcases fin2_eq_zero_or_one (x i) with hx | hx <;>
      rcases fin2_eq_zero_or_one (y i) with hy | hy <;>
      simp [hx, hy]
  have hsum :
      (∑ i : Fin n, ((if x i ≠ y i then 1 else 0) + 2 * ((x i).val * (y i).val))) =
        ∑ i : Fin n, ((x i).val + (y i).val) :=
    Finset.sum_congr rfl (fun i _ => hpoint i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  omega

lemma hammingDist_tailWord_le {n : ℕ} (x y : Fin (n + 1) → Fin 2) :
    hammingDist (tailWord x) (tailWord y) ≤ hammingDist x y := by
  rw [hammingDist_eq_sum_diffBit, hammingDist_eq_sum_diffBit, Fin.sum_univ_succ]
  have heq : (∑ i : Fin n, diffBit x y i.succ) =
      ∑ i : Fin n, diffBit (tailWord x) (tailWord y) i := rfl
  rw [heq]
  omega

lemma hammingDist_le_tailWord_succ {n : ℕ} (x y : Fin (n + 1) → Fin 2) :
    hammingDist x y ≤ hammingDist (tailWord x) (tailWord y) + 1 := by
  rw [hammingDist_eq_sum_diffBit, hammingDist_eq_sum_diffBit, Fin.sum_univ_succ]
  have heq : (∑ i : Fin n, diffBit x y i.succ) =
      ∑ i : Fin n, diffBit (tailWord x) (tailWord y) i := rfl
  rw [heq]
  have h0 : diffBit x y 0 ≤ 1 := by unfold diffBit; split_ifs <;> omega
  omega

theorem exists_evenDist_code_eq_card {n e : ℕ} (he : 1 ≤ e)
    {C : Finset (Fin (n + 1) → Fin 2)} (hC : IsCode (2 * e) C) :
    ∃ C' : Finset (Fin (n + 1) → Fin 2),
      C'.card = C.card ∧ IsCode (2 * e) C' ∧
      ∀ x ∈ C', ∀ y ∈ C', hammingDist x y % 2 = 0 := by
  classical
  have hinj_tail : Set.InjOn tailWord (C : Set (Fin (n + 1) → Fin 2)) := by
    intro x hx y hy htail
    by_contra hne
    have hd : 2 * e ≤ hammingDist x y := hC x hx y hy hne
    have hle := hammingDist_le_tailWord_succ x y
    rw [htail, hammingDist_self] at hle
    omega
  set C_tail := C.image tailWord
  set C' := C_tail.image extendParity
  refine ⟨C', ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ extendParity_injective,
        Finset.card_image_of_injOn hinj_tail]
  · intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨u0, hu0, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨v0, hv0, rfl⟩
    rcases Finset.mem_image.mp hu0 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv0 with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := by intro heq; subst heq; exact huv rfl
    have hd_xy : 2 * e ≤ hammingDist x y := hC x hx y hy hxy
    have hle1 := hammingDist_le_tailWord_succ x y
    have hle2 := hammingDist_tailWord_le (extendParity (tailWord x)) (extendParity (tailWord y))
    rw [tailWord_extendParity, tailWord_extendParity] at hle2
    have hmod : hammingDist (extendParity (tailWord x)) (extendParity (tailWord y)) % 2 = 0 := by
      rw [hammingDist_mod_two_eq]
      have h1 := bitWeight_extendParity_mod_two (tailWord x)
      have h2 := bitWeight_extendParity_mod_two (tailWord y)
      omega
    omega
  · intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨u0, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨v0, _, rfl⟩
    rw [hammingDist_mod_two_eq]
    have h1 := bitWeight_extendParity_mod_two u0
    have h2 := bitWeight_extendParity_mod_two v0
    omega

/-! ## 2. Integral-Free Krawtchouk Polynomials & Walsh Character Positivity -/

/-- Binary Krawtchouk polynomial `K_t(w; n) = ∑_{j=0}^t (-1)^j C(w, j) C(n - w, t - j)` over `ℤ`. -/
def krawtchouk (n t w : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (t + 1),
    (-1 : ℤ) ^ j * (Nat.choose w j : ℤ) * (Nat.choose (n - w) (t - j) : ℤ)

lemma krawtchouk_zero_deg (n w : ℕ) : krawtchouk n 0 w = 1 := by
  unfold krawtchouk; simp

lemma krawtchouk_zero_len_succ (t w : ℕ) (hw : w = 0) :
    krawtchouk 0 (t + 1) w = 0 := by
  subst hw
  unfold krawtchouk
  apply Finset.sum_eq_zero
  intro j hj
  rcases j with _ | j'
  · simp [Nat.choose_zero_succ]
  · simp [Nat.choose_zero_succ]

/-- Pascal recurrence when adding a `+1` factor (`w` unchanged, `n ↦ n + 1`, with `w ≤ n`). -/
lemma krawtchouk_succ_same {n t w : ℕ} (hw : w ≤ n) :
    krawtchouk (n + 1) (t + 1) w = krawtchouk n (t + 1) w + krawtchouk n t w := by
  unfold krawtchouk
  have hsub : n + 1 - w = (n - w) + 1 := by omega
  rw [hsub]
  -- Split `j ≤ t` vs `j = t + 1` in `Finset.range (t + 2)`!
  conv_lhs => rw [Finset.sum_range_succ]
  conv_rhs => rw [Finset.sum_range_succ]
  have hlast1 : t + 1 - (t + 1) = 0 := by omega
  simp only [hlast1, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hsplit :
      (∑ x ∈ Finset.range (t + 1),
        (-1 : ℤ) ^ x * (Nat.choose w x : ℤ) * (Nat.choose (n - w + 1) (t + 1 - x) : ℤ)) =
      (∑ x ∈ Finset.range (t + 1),
        (-1 : ℤ) ^ x * (Nat.choose w x : ℤ) * (Nat.choose (n - w) (t + 1 - x) : ℤ)) +
      (∑ x ∈ Finset.range (t + 1),
        (-1 : ℤ) ^ x * (Nat.choose w x : ℤ) * (Nat.choose (n - w) (t - x) : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have htsub : t + 1 - j = (t - j) + 1 := by omega
    rw [htsub, Nat.choose_succ_succ, Nat.cast_add]
    ring
  rw [hsplit]
  ring

/-- Pascal recurrence when adding a `-1` factor (`w ↦ w + 1`, `n ↦ n + 1`, with `w ≤ n`). -/
lemma krawtchouk_succ_diff {n t w : ℕ} (hw : w ≤ n) :
    krawtchouk (n + 1) (t + 1) (w + 1) = krawtchouk n (t + 1) w - krawtchouk n t w := by
  unfold krawtchouk
  have hsub : n + 1 - (w + 1) = n - w := by omega
  rw [hsub]
  -- Split off `j = 0` from `Finset.range (t + 2)` using `Finset.sum_range_succ'`!
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.add_sub_add_right]
  have hsplit :
      (∑ k ∈ Finset.range (t + 1),
        (-1 : ℤ) ^ (k + 1) * (Nat.choose (w + 1) (k + 1) : ℤ) *
          (Nat.choose (n - w) (t - k) : ℤ)) =
      (∑ k ∈ Finset.range (t + 1),
        (-1 : ℤ) ^ (k + 1) * (Nat.choose w (k + 1) : ℤ) *
          (Nat.choose (n - w) (t - k) : ℤ)) -
      (∑ k ∈ Finset.range (t + 1),
        (-1 : ℤ) ^ k * (Nat.choose w k : ℤ) *
          (Nat.choose (n - w) (t - k) : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring
  rw [hsplit]
  ring

/-- General finite-set identity: for any `U : Finset α` and `±1`-valued `g : α → ℤ`,
`∑_{S ∈ powersetCard t U} ∏_{a ∈ S} g a = krawtchouk U.card t |{a ∈ U | g a = -1}|`. -/
lemma sum_powersetCard_prod_pm_one {α : Type*} [DecidableEq α]
    (U : Finset α) (g : α → ℤ) (hg : ∀ a ∈ U, g a = 1 ∨ g a = -1) :
    ∀ t : ℕ,
      (∑ S ∈ U.powersetCard t, ∏ a ∈ S, g a) =
        krawtchouk U.card t (U.filter (fun a => g a = -1)).card := by
  induction U using Finset.induction_on with
  | empty =>
    intro t
    rcases t with _ | t'
    · simp [Finset.powersetCard_zero, krawtchouk_zero_deg]
    · have hemp : (∅ : Finset α).powersetCard (t' + 1) = ∅ := by
        ext S
        simp only [Finset.mem_powersetCard, Finset.subset_empty]
        constructor
        · rintro ⟨rfl, hc⟩; simp at hc
        · intro h; cases h
      rw [hemp, Finset.sum_empty]
      simp [krawtchouk_zero_len_succ]
  | @insert x U hx ih =>
    have hgU : ∀ a ∈ U, g a = 1 ∨ g a = -1 :=
      fun a ha => hg a (Finset.mem_insert_of_mem ha)
    have hgx : g x = 1 ∨ g x = -1 := hg x (Finset.mem_insert_self x U)
    have hw_le : (U.filter (fun a => g a = -1)).card ≤ U.card :=
      Finset.card_filter_le _ _
    intro t
    rcases t with _ | t'
    · simp [Finset.powersetCard_zero, krawtchouk_zero_deg]
    · rw [Finset.powersetCard_succ_insert hx t']
      have hdisj : Disjoint (U.powersetCard (t' + 1)) ((U.powersetCard t').image (insert x)) := by
        rw [Finset.disjoint_left]
        intro S hS1 hS2
        rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
        have hSU : insert x T ⊆ U := (Finset.mem_powersetCard.mp hS1).1
        exact hx (hSU (Finset.mem_insert_self x T))
      rw [Finset.sum_union hdisj]
      have himg :
          (∑ S ∈ (U.powersetCard t').image (insert x), ∏ a ∈ S, g a) =
            g x * ∑ T ∈ U.powersetCard t', ∏ a ∈ T, g a := by
        have hinj : Set.InjOn (insert x) (U.powersetCard t' : Set (Finset α)) := by
          intro T1 hT1 T2 hT2 heq
          have hx1 : x ∉ T1 := fun h => hx ((Finset.mem_powersetCard.mp hT1).1 h)
          have hx2 : x ∉ T2 := fun h => hx ((Finset.mem_powersetCard.mp hT2).1 h)
          ext y
          by_cases hyx : y = x
          · subst hyx; simp [hx1, hx2]
          · have hm : y ∈ insert x T1 ↔ y ∈ insert x T2 := by rw [heq]
            simpa [Finset.mem_insert, hyx] using hm
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro T hT
        have hxT : x ∉ T := fun h => hx ((Finset.mem_powersetCard.mp hT).1 h)
        exact Finset.prod_insert hxT
      rw [himg, ih hgU (t' + 1), ih hgU t', Finset.card_insert_of_notMem hx]
      rw [Finset.filter_insert]
      rcases hgx with h1 | hm1
      · simp only [h1, (by decide : ((1 : ℤ) = -1) = False), ite_false, one_mul]
        exact (krawtchouk_succ_same hw_le).symm
      · simp only [hm1, ↓reduceIte]
        have hx_nf : x ∉ U.filter (fun a => g a = -1) := by
          simp [hx]
        rw [Finset.card_insert_of_notMem hx_nf, krawtchouk_succ_diff hw_le]
        ring

def walshChar {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Fin 2) : ℤ :=
  ∏ i ∈ S, (if x i = 0 then (1 : ℤ) else -1)

lemma walshChar_mul {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → Fin 2) :
    walshChar S x * walshChar S y = ∏ i ∈ S, (if x i = y i then (1 : ℤ) else -1) := by
  unfold walshChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  rcases fin2_eq_zero_or_one (x i) with hx | hx <;>
    rcases fin2_eq_zero_or_one (y i) with hy | hy <;>
    simp [hx, hy]

lemma sum_walshChar_mul_eq_krawtchouk {n : ℕ} (t : ℕ) (x y : Fin n → Fin 2) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t, walshChar S x * walshChar S y) =
      krawtchouk n t (hammingDist x y) := by
  simp_rw [walshChar_mul]
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (if x i = y i then (1 : ℤ) else -1) = 1 ∨
      (if x i = y i then (1 : ℤ) else -1) = -1 := by
    intro i _; split_ifs <;> simp
  have hmain := sum_powersetCard_prod_pm_one (Finset.univ : Finset (Fin n))
    (fun i => if x i = y i then (1 : ℤ) else -1) hg t
  rw [hmain]
  have hcard_u : (Finset.univ : Finset (Fin n)).card = n := by simp [Fintype.card_fin]
  have hfilt : (Finset.univ.filter (fun i : Fin n =>
      (if x i = y i then (1 : ℤ) else -1) = -1)) =
      Finset.univ.filter (fun i : Fin n => x i ≠ y i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h <;> simp [h]
  rw [hcard_u, hfilt]
  rfl

/-- **Integral-Free Delsarte Krawtchouk Positivity**:
For any finite binary code `C` and any degree `t`, the double sum of `K_t(d_H(x, y); n)`
equals a finite sum of integer squares and is therefore nonnegative! -/
theorem sum_krawtchouk_pairs_nonneg {n : ℕ} (C : Finset (Fin n → Fin 2)) (t : ℕ) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, krawtchouk n t (hammingDist x y) := by
  have heq :
      (∑ x ∈ C, ∑ y ∈ C, krawtchouk n t (hammingDist x y)) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
          (∑ x ∈ C, walshChar S x) * (∑ y ∈ C, walshChar S y) := by
    simp_rw [← sum_walshChar_mul_eq_krawtchouk]
    calc
      (∑ x ∈ C, ∑ y ∈ C, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
          walshChar S x * walshChar S y)
          = ∑ x ∈ C, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
              ∑ y ∈ C, walshChar S x * walshChar S y := by
            refine Finset.sum_congr rfl ?_
            intro x _; exact Finset.sum_comm
      _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
            ∑ x ∈ C, ∑ y ∈ C, walshChar S x * walshChar S y := Finset.sum_comm
      _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
            (∑ x ∈ C, walshChar S x) * (∑ y ∈ C, walshChar S y) := by
            refine Finset.sum_congr rfl ?_
            intro S _
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro x _
            rw [← Finset.mul_sum]
  rw [heq]
  apply Finset.sum_nonneg
  intro S _
  exact mul_self_nonneg (∑ x ∈ C, walshChar S x)

/-! ## 3. Constant-Weight Restricted Johnson Bounds & High-Weight Cap -/

/-- `D ⊆ Fin n → Fin 2` is a constant-weight-`w` code of minimum distance at least `d`. -/
def IsCWCode {n : ℕ} (w d : ℕ) (D : Finset (Fin n → Fin 2)) : Prop :=
  (∀ x ∈ D, bitWeight x = w) ∧ IsCode d D

/-- `A(n, d, w) ≤ u`: every constant-weight-`w` code of length `n` and distance `d`
has at most `u` codewords. -/
def CWUpperBound (n w d u : ℕ) : Prop :=
  ∀ D : Finset (Fin n → Fin 2), IsCWCode w d D → D.card ≤ u

/-- Computable pure Restricted-Johnson bound `cwRJ n d w` (verified inductively below!). -/
def cwRJ : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | _n + 1, _d, 0 => 1
  | n + 1, d, w + 1 =>
    if n + 1 ≤ w + 1 then 1
    else if 2 * (w + 1) < d ∧ 2 * ((n + 1) - (w + 1)) < d then 1
    else if 2 * (w + 1) < d then 1
    else if 2 * ((n + 1) - (w + 1)) < d then 1
    else
      min (((n + 1) * cwRJ n d w) / (w + 1))
          (((n + 1) * cwRJ n d (w + 1)) / ((n + 1) - (w + 1)))

/-- Punching coordinate `i : Fin (n + 1)` out of a word (`Fin.removeNth i`). -/
def removeCoord {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → Fin 2) : Fin n → Fin 2 :=
  fun j => x (i.succAbove j)

lemma removeCoord_injOn_fiber {n : ℕ} (i : Fin (n + 1)) (b : Fin 2) :
    ∀ x y : Fin (n + 1) → Fin 2,
      x i = b → y i = b → removeCoord i x = removeCoord i y → x = y := by
  intro x y hxi hyi hrem
  funext k
  by_cases hki : k = i
  · subst hki; rw [hxi, hyi]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
    exact congr_fun hrem j

lemma hammingDist_eq_removeCoord_of_eq {n : ℕ} (i : Fin (n + 1))
    {x y : Fin (n + 1) → Fin 2} (hi : x i = y i) :
    hammingDist x y = hammingDist (removeCoord i x) (removeCoord i y) := by
  rw [hammingDist_eq_sum_diffBit, hammingDist_eq_sum_diffBit, Fin.sum_univ_succAbove _ i]
  have h0 : diffBit x y i = 0 := by simp [diffBit, hi]
  have hrest : (∑ j : Fin n, diffBit x y (i.succAbove j)) =
      ∑ j : Fin n, diffBit (removeCoord i x) (removeCoord i y) j := rfl
  rw [h0, zero_add, hrest]

lemma bitWeight_eq_removeCoord_add {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → Fin 2) :
    bitWeight x = (x i).val + bitWeight (removeCoord i x) := by
  unfold bitWeight removeCoord
  exact Fin.sum_univ_succAbove (fun k => (x k).val) i

lemma hammingDist_le_add_bitWeight {n : ℕ} (x y : Fin n → Fin 2) :
    hammingDist x y ≤ bitWeight x + bitWeight y := by
  rw [hammingDist_eq_sum_diffBit]
  unfold bitWeight diffBit
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro i _
  rcases fin2_eq_zero_or_one (x i) with hx | hx <;>
    rcases fin2_eq_zero_or_one (y i) with hy | hy <;>
    simp [hx, hy]

lemma hammingDist_le_add_compl_bitWeight {n : ℕ} (x y : Fin n → Fin 2) :
    hammingDist x y ≤ (n - bitWeight x) + (n - bitWeight y) := by
  have h1 : bitWeight x ≤ n := by
    unfold bitWeight
    calc
      (∑ i : Fin n, (x i).val) ≤ ∑ _i : Fin n, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rcases fin2_eq_zero_or_one (x i) with hx | hx <;> simp [hx]
      _ = n := by simp [Finset.sum_const, Fintype.card_fin]
  have h2 : bitWeight y ≤ n := by
    unfold bitWeight
    calc
      (∑ i : Fin n, (y i).val) ≤ ∑ _i : Fin n, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rcases fin2_eq_zero_or_one (y i) with hy | hy <;> simp [hy]
      _ = n := by simp [Finset.sum_const, Fintype.card_fin]
  have hpt :
      (∑ i : Fin n, (diffBit x y i + ((1 - (x i).val) * 0))) =
        ∑ i : Fin n, diffBit x y i := by simp
  have hbound :
      (∑ i : Fin n, diffBit x y i) + bitWeight x + bitWeight y ≤ 2 * n := by
    unfold bitWeight diffBit
    have hle :
        ∑ i : Fin n, ((if x i ≠ y i then 1 else 0) + (x i).val + (y i).val) ≤
          ∑ _i : Fin n, 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases fin2_eq_zero_or_one (x i) with hx | hx <;>
        rcases fin2_eq_zero_or_one (y i) with hy | hy <;>
        simp [hx, hy]
    have huniv : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, huniv] at hle
    omega
  rw [hammingDist_eq_sum_diffBit]
  omega

/-- Soundness of `cwRJ`: for all `n, d, w`, `CWUpperBound n w d (cwRJ n d w)` holds! -/
theorem cwUpperBound_cwRJ : ∀ (n d w : ℕ), CWUpperBound n w d (cwRJ n d w)
  | 0, d, w => by
    intro D _
    have hcard : D.card ≤ Fintype.card (Fin 0 → Fin 2) := Finset.card_le_univ D
    simpa [cwRJ] using hcard
  | n + 1, d, 0 => by
    simp only [cwRJ]
    intro D ⟨hw, _⟩
    by_contra hgt
    have htwo : 1 < D.card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp htwo
    have hx0 := hw x hx
    have hy0 := hw y hy
    have hdist := hammingDist_le_add_bitWeight x y
    rw [hx0, hy0] at hdist
    have hpos : 0 < hammingDist x y := hammingDist_pos.mpr hxy
    omega
  | n + 1, d, w + 1 => by
    classical
    intro D ⟨hw, hcode⟩
    unfold cwRJ
    split_ifs with hge hboth hlo hhi
    · -- `n + 1 ≤ w + 1`: at most 1 word (must be all-ones if `w + 1 = n + 1`, empty if `>`)
      by_contra hgt
      have htwo : 1 < D.card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp htwo
      have hwx := hw x hx
      have hwy := hw y hy
      have hc := hammingDist_le_add_compl_bitWeight x y
      rw [hwx, hwy] at hc
      have hpos : 0 < hammingDist x y := hammingDist_pos.mpr hxy
      omega
    · by_contra hgt
      have htwo : 1 < D.card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp htwo
      have hd := hcode x hx y hy hxy
      have hle := hammingDist_le_add_bitWeight x y
      rw [hw x hx, hw y hy] at hle
      omega
    · by_contra hgt
      have htwo : 1 < D.card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp htwo
      have hd := hcode x hx y hy hxy
      have hle := hammingDist_le_add_bitWeight x y
      rw [hw x hx, hw y hy] at hle
      omega
    · by_contra hgt
      have htwo : 1 < D.card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp htwo
      have hd := hcode x hx y hy hxy
      have hle := hammingDist_le_add_compl_bitWeight x y
      rw [hw x hx, hw y hy] at hle
      omega
    · -- General Restricted-Johnson case: prove BOTH 1-shortening AND 0-shortening!
      have ih1 := cwUpperBound_cwRJ n d w
      have ih0 := cwUpperBound_cwRJ n d (w + 1)
      apply le_min
      · -- 1-shortening: `(w + 1) * D.card ≤ (n + 1) * cwRJ n d w`
        apply Nat.le_div_iff_mul_le (by omega) |>.mpr
        have hsum1 :
            D.card * (w + 1) = ∑ i : Fin (n + 1), (D.filter (fun x => x i = 1)).card := by
          calc
            D.card * (w + 1) = ∑ x ∈ D, bitWeight x := by
              rw [Finset.sum_congr rfl (fun x hx => hw x hx), Finset.sum_const, smul_eq_mul]
            _ = ∑ x ∈ D, ∑ i : Fin (n + 1), (x i).val := rfl
            _ = ∑ i : Fin (n + 1), ∑ x ∈ D, (x i).val := Finset.sum_comm
            _ = ∑ i : Fin (n + 1), (D.filter (fun x => x i = 1)).card := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ => ?_
              rcases fin2_eq_zero_or_one (x i) with h0 | h1
              · simp [h0]
              · simp [h1]
        rw [hsum1]
        calc
          (∑ i : Fin (n + 1), (D.filter (fun x => x i = 1)).card)
              ≤ ∑ _i : Fin (n + 1), cwRJ n d w := by
                refine Finset.sum_le_sum fun i _ => ?_
                set Fi := (D.filter (fun x => x i = 1)).image (removeCoord i)
                have hcard_eq : (D.filter (fun x => x i = 1)).card = Fi.card := by
                  symm; apply Finset.card_image_of_injOn
                  intro x hx y hy heq
                  rw [Finset.mem_coe, Finset.mem_filter] at hx hy
                  exact removeCoord_injOn_fiber i 1 x y hx.2 hy.2 heq
                rw [hcard_eq]
                apply ih1 Fi
                constructor
                · intro u hu
                  rcases Finset.mem_image.mp hu with ⟨x, hxF, rfl⟩
                  rw [Finset.mem_filter] at hxF
                  have hbw := bitWeight_eq_removeCoord_add i x
                  rw [hw x hxF.1, hxF.2] at hbw
                  simp at hbw; omega
                · intro u hu v hv huv
                  rcases Finset.mem_image.mp hu with ⟨x, hxF, rfl⟩
                  rcases Finset.mem_image.mp hv with ⟨y, hyF, rfl⟩
                  rw [Finset.mem_filter] at hxF hyF
                  have hxy : x ≠ y := fun h => huv (congr_arg (removeCoord i) h)
                  have hd := hcode x hxF.1 y hyF.1 hxy
                  rwa [hammingDist_eq_removeCoord_of_eq i (hxF.2.trans hyF.2.symm)] at hd
          _ = (n + 1) * cwRJ n d w := by simp [Finset.sum_const, Fintype.card_fin]
      · -- 0-shortening: `((n + 1) - (w + 1)) * D.card ≤ (n + 1) * cwRJ n d (w + 1)`
        apply Nat.le_div_iff_mul_le (by omega) |>.mpr
        have hsum0 :
            D.card * ((n + 1) - (w + 1)) =
              ∑ i : Fin (n + 1), (D.filter (fun x => x i = 0)).card := by
          have hrow : ∀ x ∈ D,
              (Finset.univ.filter (fun i : Fin (n + 1) => x i = 0)).card =
                (n + 1) - (w + 1) := by
            intro x hx
            have htot :
                (Finset.univ.filter (fun i : Fin (n + 1) => x i = 0)).card + bitWeight x =
                  n + 1 := by
              unfold bitWeight
              rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
              have h1 : ∀ i : Fin (n + 1), (if x i = 0 then 1 else 0) + (x i).val = 1 := by
                intro i
                rcases fin2_eq_zero_or_one (x i) with h0 | h1
                · simp [h0]
                · simp [h1]
              rw [Finset.sum_congr rfl (fun i _ => h1 i)]
              simp [Finset.sum_const, Fintype.card_fin]
            rw [hw x hx] at htot
            omega
          calc
            D.card * ((n + 1) - (w + 1))
                = ∑ x ∈ D, (Finset.univ.filter (fun i : Fin (n + 1) => x i = 0)).card := by
                  rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
            _ = ∑ x ∈ D, ∑ i : Fin (n + 1), (if x i = 0 then 1 else 0) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            _ = ∑ i : Fin (n + 1), ∑ x ∈ D, (if x i = 0 then 1 else 0) := Finset.sum_comm
            _ = ∑ i : Fin (n + 1), (D.filter (fun x => x i = 0)).card := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [hsum0]
        calc
          (∑ i : Fin (n + 1), (D.filter (fun x => x i = 0)).card)
              ≤ ∑ _i : Fin (n + 1), cwRJ n d (w + 1) := by
                refine Finset.sum_le_sum fun i _ => ?_
                set Fi := (D.filter (fun x => x i = 0)).image (removeCoord i)
                have hcard_eq : (D.filter (fun x => x i = 0)).card = Fi.card := by
                  symm; apply Finset.card_image_of_injOn
                  intro x hx y hy heq
                  rw [Finset.mem_coe, Finset.mem_filter] at hx hy
                  exact removeCoord_injOn_fiber i 0 x y hx.2 hy.2 heq
                rw [hcard_eq]
                apply ih0 Fi
                constructor
                · intro u hu
                  rcases Finset.mem_image.mp hu with ⟨x, hxF, rfl⟩
                  rw [Finset.mem_filter] at hxF
                  have hbw := bitWeight_eq_removeCoord_add i x
                  rw [hw x hxF.1, hxF.2] at hbw
                  simpa using hbw.symm
                · intro u hu v hv huv
                  rcases Finset.mem_image.mp hu with ⟨x, hxF, rfl⟩
                  rcases Finset.mem_image.mp hv with ⟨y, hyF, rfl⟩
                  rw [Finset.mem_filter] at hxF hyF
                  have hxy : x ≠ y := fun h => huv (congr_arg (removeCoord i) h)
                  have hd := hcode x hxF.1 y hyF.1 hxy
                  rwa [hammingDist_eq_removeCoord_of_eq i (hxF.2.trans hyF.2.symm)] at hd
          _ = (n + 1) * cwRJ n d (w + 1) := by simp [Finset.sum_const, Fintype.card_fin]

/-- Bitwise XOR of two words in `Fin m → Fin 2`: `(x ⊕ y) i = 1` iff `x i ≠ y i`. -/
def xorWord {m : ℕ} (x y : Fin m → Fin 2) : Fin m → Fin 2 :=
  fun i => if x i ≠ y i then 1 else 0

lemma xorWord_injective_left {m : ℕ} (x : Fin m → Fin 2) :
    Function.Injective (xorWord x) := by
  intro y z h
  funext i
  have hi := congr_fun h i
  simp only [xorWord] at hi
  rcases fin2_eq_zero_or_one (x i) with hx | hx <;>
    rcases fin2_eq_zero_or_one (y i) with hy | hy <;>
    rcases fin2_eq_zero_or_one (z i) with hz | hz <;>
    simp_all

lemma bitWeight_xorWord {m : ℕ} (x y : Fin m → Fin 2) :
    bitWeight (xorWord x y) = hammingDist x y := by
  rw [hammingDist_eq_sum_diffBit]
  unfold bitWeight xorWord diffBit
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

lemma hammingDist_xorWord {m : ℕ} (x y z : Fin m → Fin 2) :
    hammingDist (xorWord x y) (xorWord x z) = hammingDist y z := by
  rw [hammingDist_eq_sum_diffBit, hammingDist_eq_sum_diffBit]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold xorWord diffBit
  rcases fin2_eq_zero_or_one (x i) with hx | hx <;>
    rcases fin2_eq_zero_or_one (y i) with hy | hy <;>
    rcases fin2_eq_zero_or_one (z i) with hz | hz <;>
    simp [hx, hy, hz]

/-- Every distance-`w` shell around `x ∈ C` has cardinality at most `cwRJ m d w`! -/
lemma card_shell_le_cwRJ {m d : ℕ} {C : Finset (Fin m → Fin 2)} (hC : IsCode d C)
    (x : Fin m → Fin 2) (w : ℕ) :
    (C.filter (fun y => hammingDist x y = w)).card ≤ cwRJ m d w := by
  classical
  set S := C.filter (fun y => hammingDist x y = w)
  set D := S.image (xorWord x)
  have hcard : S.card = D.card :=
    (Finset.card_image_of_injective S (xorWord_injective_left x)).symm
  rw [hcard]
  apply cwUpperBound_cwRJ m d w D
  constructor
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨y, hyS, rfl⟩
    rw [Finset.mem_filter] at hyS
    rw [bitWeight_xorWord, hyS.2]
  · intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨y, hyS, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨z, hzS, rfl⟩
    rw [Finset.mem_filter] at hyS hzS
    have hyz : y ≠ z := fun h => huv (congr_arg (xorWord x) h)
    rw [hammingDist_xorWord]
    exact hC y hyS.1 z hzS.1 hyz

/-- High-weight complement cap around `x`: at most ONE codeword `y ∈ C` can satisfy
`2 * (m - hammingDist x y) < d`! -/
lemma card_high_dist_le_one {m d : ℕ} {C : Finset (Fin m → Fin 2)} (hC : IsCode d C)
    (x : Fin m → Fin 2) :
    (C.filter (fun y => 2 * (m - hammingDist x y) < d)).card ≤ 1 := by
  by_contra hgt
  have htwo : 1 < (C.filter (fun y => 2 * (m - hammingDist x y) < d)).card := by omega
  obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp htwo
  rw [Finset.mem_filter] at hy hz
  have hd : d ≤ hammingDist y z := hC y hy.1 z hz.1 hyz
  have htri : hammingDist y z ≤ (m - hammingDist x y) + (m - hammingDist x z) := by
    rw [← hammingDist_xorWord x y z]
    have hc := hammingDist_le_add_compl_bitWeight (xorWord x y) (xorWord x z)
    rwa [bitWeight_xorWord, bitWeight_xorWord] at hc
  omega

/-! ## 4. Pure-Kernel Unified Integer Dual Certificate Verifier -/

/-- Dual polynomial `F(w) = ∑_{t < α.length} α[t] * K_t(w; m)` over `ℤ`. -/
def evalKrawPoly (m : ℕ) (α : List ℕ) (w : ℕ) : ℤ :=
  ∑ t ∈ Finset.range α.length, (α.getD t 0 : ℤ) * krawtchouk m t w

/-- Sum of `β[w] * cwRJ m d w` over `w ∈ Finset.range (m + 1)`. -/
def sumCWContrib (m d : ℕ) (β : List ℕ) : ℤ :=
  ∑ w ∈ Finset.range (m + 1), (β.getD w 0 : ℤ) * (cwRJ m d w : ℤ)

/-- Decidable certificate check for `(m, d, k)` with `m = n + 1`, `d = 2 * e` (`1 ≤ e`):
`α` = Krawtchouk multipliers (`α[0] > 0`), `β` = constant-weight `cwRJ` multipliers
indexed by `w = 0..m`, and `γ` = high-weight complement-cap multiplier! -/
def checkDelsarteCWCert (m e k : ℕ) (α β : List ℕ) (γ : ℕ) : Bool :=
  let d := 2 * e
  (1 ≤ e) &&
  (0 < α.getD 0 0) &&
  ((List.range (m + 1)).all fun w =>
    if d ≤ w ∧ w % 2 = 0 then
      decide (evalKrawPoly m α w - (β.getD w 0 : ℤ) -
        (if 2 * (m - w) < d then (γ : ℤ) else 0) ≤ 0)
    else true) &&
  decide (evalKrawPoly m α 0 + sumCWContrib m d β + (γ : ℤ) <
    (α.getD 0 0 : ℤ) * ((k : ℤ) + 1))

/-- **Master Pure-Kernel Integer Dual Delsarte–Johnson–Tail Theorem**:
Whenever `checkDelsarteCWCert (n + 1) e k α β γ = true`, `UpperBound (n + 1) (2 * e) k`
holds unconditionally! -/
theorem upperBound_of_delsarteCWCert {n e k : ℕ} {α β : List ℕ} {γ : ℕ}
    (hcert : checkDelsarteCWCert (n + 1) e k α β γ = true) :
    UpperBound (n + 1) (2 * e) k := by
  classical
  set m := n + 1
  set d := 2 * e
  unfold checkDelsarteCWCert at hcert
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨he, hα0_pos⟩, hweights⟩, hobj⟩
  intro C_orig hC_orig
  obtain ⟨C, hcard_eq, hC, heven⟩ := exists_evenDist_code_eq_card he hC_orig
  rw [← hcard_eq]
  by_cases hC_emp : C.card = 0
  · omega
  have hC_pos : (0 : ℤ) < (C.card : ℤ) := by positivity
  -- Step 1: Lower bound `α[0] * |C|^2 ≤ ∑_{x,y ∈ C} evalKrawPoly m α (hammingDist x y)`!
  have hkraw_lo :
      (α.getD 0 0 : ℤ) * (C.card : ℤ) * (C.card : ℤ) ≤
        ∑ x ∈ C, ∑ y ∈ C, evalKrawPoly m α (hammingDist x y) := by
    unfold evalKrawPoly
    have hswap :
        (∑ x ∈ C, ∑ y ∈ C, ∑ t ∈ Finset.range α.length,
            (α.getD t 0 : ℤ) * krawtchouk m t (hammingDist x y)) =
          ∑ t ∈ Finset.range α.length,
            (α.getD t 0 : ℤ) * ∑ x ∈ C, ∑ y ∈ C, krawtchouk m t (hammingDist x y) := by
      calc
        _ = ∑ x ∈ C, ∑ t ∈ Finset.range α.length,
              ∑ y ∈ C, (α.getD t 0 : ℤ) * krawtchouk m t (hammingDist x y) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ t ∈ Finset.range α.length,
              ∑ x ∈ C, ∑ y ∈ C, (α.getD t 0 : ℤ) * krawtchouk m t (hammingDist x y) :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
    rw [hswap]
    have hlen_pos : 0 < α.length := by
      rcases α with _ | ⟨a0, tl⟩
      · simp at hα0_pos
      · simp
    have h0_mem : 0 ∈ Finset.range α.length := Finset.mem_range.mpr hlen_pos
    calc
      (α.getD 0 0 : ℤ) * (C.card : ℤ) * (C.card : ℤ)
          = (α.getD 0 0 : ℤ) * ∑ x ∈ C, ∑ y ∈ C, krawtchouk m 0 (hammingDist x y) := by
            simp [krawtchouk_zero_deg, Finset.sum_const, mul_assoc]
      _ ≤ ∑ t ∈ Finset.range α.length,
            (α.getD t 0 : ℤ) * ∑ x ∈ C, ∑ y ∈ C, krawtchouk m t (hammingDist x y) := by
            refine Finset.single_le_sum
              (f := fun t => (α.getD t 0 : ℤ) * ∑ x ∈ C, ∑ y ∈ C, krawtchouk m t (hammingDist x y))
              (fun t _ => ?_) h0_mem
            exact mul_nonneg (Nat.cast_nonneg _) (sum_krawtchouk_pairs_nonneg C t)
  -- Step 2: Upper bound CW + High-Weight penalties over `(x, y) ∈ C × C`!
  have hpen_nonneg :
      0 ≤ (C.card : ℤ) * (sumCWContrib m d β + (γ : ℤ)) -
          ∑ x ∈ C, ∑ y ∈ C,
            ((if x = y then (0 : ℤ) else (β.getD (hammingDist x y) 0 : ℤ)) +
             (if x ≠ y ∧ 2 * (m - hammingDist x y) < d then (γ : ℤ) else 0)) := by
    -- Prove per-row for each `x ∈ C`!
    have hrow : ∀ x ∈ C,
        (∑ y ∈ C,
          ((if x = y then (0 : ℤ) else (β.getD (hammingDist x y) 0 : ℤ)) +
           (if x ≠ y ∧ 2 * (m - hammingDist x y) < d then (γ : ℤ) else 0))) ≤
          sumCWContrib m d β + (γ : ℤ) := by
      intro x hx
      rw [Finset.sum_add_distrib]
      apply add_le_add
      · -- CW sum over `w = 0..m`
        unfold sumCWContrib
        have hpart :
            (∑ y ∈ C, (if x = y then (0 : ℤ) else (β.getD (hammingDist x y) 0 : ℤ))) ≤
              ∑ w ∈ Finset.range (m + 1),
                (β.getD w 0 : ℤ) * ((C.filter (fun y => hammingDist x y = w)).card : ℤ) := by
          have hpt : ∀ y ∈ C,
              (if x = y then (0 : ℤ) else (β.getD (hammingDist x y) 0 : ℤ)) ≤
                ∑ w ∈ Finset.range (m + 1),
                  if hammingDist x y = w then (β.getD w 0 : ℤ) else 0 := by
            intro y hy
            split_ifs with hxy
            · apply Finset.sum_nonneg; intro w _; split_ifs <;> positivity
            · have hw_lt : hammingDist x y < m + 1 := by
                have hle := hammingDist_le_card_fintype (x := x) (y := y)
                simp only [Fintype.card_fin] at hle
                omega
              rw [Finset.sum_ite_eq _ (hammingDist x y)]
              simp [Finset.mem_range.mpr hw_lt]
          calc
            _ ≤ ∑ y ∈ C, ∑ w ∈ Finset.range (m + 1),
                  if hammingDist x y = w then (β.getD w 0 : ℤ) else 0 :=
                Finset.sum_le_sum hpt
            _ = ∑ w ∈ Finset.range (m + 1), ∑ y ∈ C,
                  if hammingDist x y = w then (β.getD w 0 : ℤ) else 0 := Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        refine hpart.trans (Finset.sum_le_sum fun w _ => ?_)
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_shell_le_cwRJ hC x w))
          (Nat.cast_nonneg _)
      · -- High-weight cap `≤ γ`
        have hhi_sub :
            (∑ y ∈ C, if x ≠ y ∧ 2 * (m - hammingDist x y) < d then (γ : ℤ) else 0) ≤
              ((C.filter (fun y => 2 * (m - hammingDist x y) < d)).card : ℤ) * (γ : ℤ) := by
          rw [← Finset.sum_filter]
          have hsub : C.filter (fun y => x ≠ y ∧ 2 * (m - hammingDist x y) < d) ⊆
              C.filter (fun y => 2 * (m - hammingDist x y) < d) := by
            intro y hy; simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.2⟩
          calc
            _ = ((C.filter (fun y => x ≠ y ∧ 2 * (m - hammingDist x y) < d)).card : ℤ) * (γ : ℤ) := by
              simp [Finset.sum_const]
            _ ≤ _ := mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg _)
        have hle1 := card_high_dist_le_one hC x
        have h1z : ((C.filter (fun y => 2 * (m - hammingDist x y) < d)).card : ℤ) * (γ : ℤ) ≤
            1 * (γ : ℤ) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle1) (Nat.cast_nonneg _)
        linarith
    have hsum_rows := Finset.sum_le_sum hrow
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum_rows
    linarith
  -- Step 3: Pointwise on `(x, y) ∈ C × C`:
  --   if `x = y`: `evalKrawPoly m α 0`
  --   if `x ≠ y`: `evalKrawPoly m α w - β[w] - (if 2*(m-w)<d then γ else 0) ≤ 0`!
  have hpair_ub :
      (∑ x ∈ C, ∑ y ∈ C,
        (evalKrawPoly m α (hammingDist x y) -
         ((if x = y then (0 : ℤ) else (β.getD (hammingDist x y) 0 : ℤ)) +
          (if x ≠ y ∧ 2 * (m - hammingDist x y) < d then (γ : ℤ) else 0)))) ≤
        (C.card : ℤ) * evalKrawPoly m α 0 := by
    have hrow2 : ∀ x ∈ C,
        (∑ y ∈ C,
          (evalKrawPoly m α (hammingDist x y) -
           ((if x = y then (0 : ℤ) else (β.getD (hammingDist x y) 0 : ℤ)) +
            (if x ≠ y ∧ 2 * (m - hammingDist x y) < d then (γ : ℤ) else 0)))) ≤
          evalKrawPoly m α 0 := by
      intro x hx
      rw [← Finset.insert_erase hx, Finset.sum_insert (Finset.notMem_erase x C)]
      simp only [↓reduceIte, hammingDist_self, ne_eq, not_true_eq_false, false_and, add_zero, sub_zero]
      have herase_nonpos :
          (∑ y ∈ C.erase x,
            (evalKrawPoly m α (hammingDist x y) -
             ((if x = y then (0 : ℤ) else (β.getD (hammingDist x y) 0 : ℤ)) +
              (if x ≠ y ∧ 2 * (m - hammingDist x y) < d then (γ : ℤ) else 0)))) ≤ 0 := by
        apply Finset.sum_nonpos
        intro y hy
        rw [Finset.mem_erase] at hy
        have hxy : x ≠ y := hy.1.symm
        have hd_xy : d ≤ hammingDist x y := hC x hx y hy.2 hxy
        have hev_xy : hammingDist x y % 2 = 0 := heven x hx y hy.2
        have hw_lt : hammingDist x y < m + 1 := by
          have hle := hammingDist_le_card_fintype (x := x) (y := y)
          simp only [Fintype.card_fin] at hle; omega
        have hw_cond := hweights (hammingDist x y) (by omega)
        have hd_xy' : 2 * e ≤ hammingDist x y := hd_xy
        simp only [hd_xy', hev_xy, and_self, ↓reduceIte, decide_eq_true_eq] at hw_cond
        simp only [hxy, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
        linarith
      linarith
    have hs := Finset.sum_le_sum hrow2
    simpa [Finset.sum_const, nsmul_eq_mul] using hs
  -- Step 4: Combine Steps 1, 2, 3 and cancel `|C| > 0`!
  simp only [Finset.sum_sub_distrib] at hpair_ub
  have hcomb :
      (α.getD 0 0 : ℤ) * (C.card : ℤ) * (C.card : ℤ) ≤
        (C.card : ℤ) * (evalKrawPoly m α 0 + sumCWContrib m d β + (γ : ℤ)) := by
    linarith
  have hstrict :
      (C.card : ℤ) * (evalKrawPoly m α 0 + sumCWContrib m d β + (γ : ℤ)) <
        (C.card : ℤ) * ((α.getD 0 0 : ℤ) * ((k : ℤ) + 1)) :=
    mul_lt_mul_of_pos_left hobj hC_pos
  have hfin :
      (α.getD 0 0 : ℤ) * (C.card : ℤ) * (C.card : ℤ) <
        (α.getD 0 0 : ℤ) * (C.card : ℤ) * ((k : ℤ) + 1) := by linarith
  have hpos_prod : (0 : ℤ) < (α.getD 0 0 : ℤ) * (C.card : ℤ) := by positivity
  have hcard_lt : (C.card : ℤ) < (k : ℤ) + 1 := lt_of_mul_lt_mul_left hfin (le_of_lt hpos_prod)
  omega

end LeapsInBounds.BinaryCode
