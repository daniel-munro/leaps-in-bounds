import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.Split
import LeapsInBounds.Proofs.KissingNumber10Upper552.Cover.Bern
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
open Finset
structure Lay where
  V : ℕ
  B : ℕ
  m0 : ℕ
  m1 : ℕ
  m2 : ℕ
deriving Repr, DecidableEq
def Lay.F (L : Lay) : ℕ := (L.m0 + 1) * (L.m1 + 1) * (L.m2 + 1)
def fl (L : Lay) (i j k : ℕ) : ℕ := (i * (L.m1 + 1) + j) * (L.m2 + 1) + k
def Lay.S (L : Lay) : ℕ → ℕ
  | 0 => (L.m1 + 1) * (L.m2 + 1)
  | 1 => L.m2 + 1
  | _ => 1
def Lay.H (L : Lay) : ℕ → ℕ
  | 0 => 1
  | 1 => L.m0 + 1
  | _ => (L.m0 + 1) * (L.m1 + 1)
def Lay.m (L : Lay) : ℕ → ℕ
  | 0 => L.m0
  | 1 => L.m1
  | _ => L.m2
def splitA (L : Lay) (a X : ℕ) : ℕ × ℕ := splitG L.V (L.S a) (L.m a) (L.H a) X
theorem Lay.F_eq (L : Lay) (a : ℕ) : L.F = L.H a * (L.m a + 1) * L.S a := by
  unfold Lay.F Lay.H Lay.m Lay.S
  rcases a with _ | _ | a <;> simp only <;> ring
theorem fl_lt (L : Lay) {i j k : ℕ} (hi : i < L.m0 + 1) (hj : j < L.m1 + 1) (hk : k < L.m2 + 1) :
    fl L i j k < L.F := by
  unfold fl Lay.F
  have h1 : i * (L.m1 + 1) + j < (L.m0 + 1) * (L.m1 + 1) := by nlinarith
  have h2 : (i * (L.m1 + 1) + j + 1) * (L.m2 + 1) ≤ (L.m0 + 1) * (L.m1 + 1) * (L.m2 + 1) :=
    Nat.mul_le_mul_right _ h1
  nlinarith
noncomputable def bsum (L : Lay) (K : ℕ) (f : ℕ → ℕ) (s0 s1 s2 : ℝ) : ℝ :=
  ∑ i ∈ range (L.m0 + 1), ∑ j ∈ range (L.m1 + 1), ∑ k ∈ range (L.m2 + 1),
    ((f (fl L i j k) : ℝ) - K) * (bb L.m0 i s0 * bb L.m1 j s1 * bb L.m2 k s2)
def I01 (s : ℝ) : Prop := 0 ≤ s ∧ s ≤ 1
def Inv (L : Lay) (K : ℕ) (g : ℝ → ℝ → ℝ → ℝ) (X : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, X = packF L.V f L.F ∧ (∀ φ < L.F, f φ < 2 ^ L.B) ∧
    ∀ s0 s1 s2, I01 s0 → I01 s1 → I01 s2 → g s0 s1 s2 ≤ bsum L K f s0 s1 s2
noncomputable def halfL : ℕ → (ℝ → ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ → ℝ)
  | 0, g => fun s0 s1 s2 => g (s0 / 2) s1 s2
  | 1, g => fun s0 s1 s2 => g s0 (s1 / 2) s2
  | _, g => fun s0 s1 s2 => g s0 s1 (s2 / 2)
noncomputable def halfR : ℕ → (ℝ → ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ → ℝ)
  | 0, g => fun s0 s1 s2 => g ((1 + s0) / 2) s1 s2
  | 1, g => fun s0 s1 s2 => g s0 ((1 + s1) / 2) s2
  | _, g => fun s0 s1 s2 => g s0 s1 ((1 + s2) / 2)
theorem bsum_ax0 (L : Lay) (K : ℕ) (f : ℕ → ℕ) (s0 s1 s2 : ℝ) : bsum L K f s0 s1 s2 =
    ∑ j ∈ range (L.m1 + 1), ∑ k ∈ range (L.m2 + 1), (bb L.m1 j s1 * bb L.m2 k s2) *
      ∑ i ∈ range (L.m0 + 1), ((f (fl L i j k) : ℝ) - K) * bb L.m0 i s0 := by
  unfold bsum; rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
theorem bsum_ax1 (L : Lay) (K : ℕ) (f : ℕ → ℕ) (s0 s1 s2 : ℝ) : bsum L K f s0 s1 s2 =
    ∑ i ∈ range (L.m0 + 1), ∑ k ∈ range (L.m2 + 1), (bb L.m0 i s0 * bb L.m2 k s2) *
      ∑ j ∈ range (L.m1 + 1), ((f (fl L i j k) : ℝ) - K) * bb L.m1 j s1 := by
  unfold bsum; refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
theorem bsum_ax2 (L : Lay) (K : ℕ) (f : ℕ → ℕ) (s0 s1 s2 : ℝ) : bsum L K f s0 s1 s2 =
    ∑ i ∈ range (L.m0 + 1), ∑ j ∈ range (L.m1 + 1), (bb L.m0 i s0 * bb L.m1 j s1) *
      ∑ k ∈ range (L.m2 + 1), ((f (fl L i j k) : ℝ) - K) * bb L.m2 k s2 := by
  unfold bsum; refine sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
theorem fl_ax0 (L : Lay) (i j k : ℕ) : fl L i j k = 0 * ((L.m0 + 1) * L.S 0) + i * L.S 0 + (j * (L.m2 + 1) + k) := by
  simp only [fl, Lay.S]; ring
theorem fl_ax1 (L : Lay) (i j k : ℕ) : fl L i j k = i * ((L.m1 + 1) * L.S 1) + j * L.S 1 + k := by
  simp only [fl, Lay.S]; ring
theorem fl_ax2 (L : Lay) (i j k : ℕ) : fl L i j k = (i * (L.m1 + 1) + j) * ((L.m2 + 1) * L.S 2) + k * L.S 2 + 0 := by
  simp only [fl, Lay.S]; ring
theorem wnn (L : Lay) {s0 s1 s2 : ℝ} (h0 : I01 s0) (h1 : I01 s1) (h2 : I01 s2) (i j k : ℕ) :
    0 ≤ bb L.m1 j s1 * bb L.m2 k s2 ∧ 0 ≤ bb L.m0 i s0 * bb L.m2 k s2 ∧ 0 ≤ bb L.m0 i s0 * bb L.m1 j s1 :=
  ⟨mul_nonneg (bb_nonneg _ _ h1.1 h1.2) (bb_nonneg _ _ h2.1 h2.2),
   mul_nonneg (bb_nonneg _ _ h0.1 h0.2) (bb_nonneg _ _ h2.1 h2.2),
   mul_nonneg (bb_nonneg _ _ h0.1 h0.2) (bb_nonneg _ _ h1.1 h1.2)⟩
theorem half_I01 {s : ℝ} (h : I01 s) : I01 (s / 2) ∧ I01 ((1 + s) / 2) := by
  unfold I01 at *; constructor <;> constructor <;> linarith [h.1, h.2]
theorem inv_split (L : Lay) (K : ℕ) (hV : 0 < L.V) (hB0 : L.B + L.m0 ≤ L.V) (hB1 : L.B + L.m1 ≤ L.V)
    (hB2 : L.B + L.m2 ≤ L.V) (a : ℕ) (ha : a < 3) (g : ℝ → ℝ → ℝ → ℝ) (X : ℕ) (hX : Inv L K g X) :
    Inv L K (halfL a g) (splitA L a X).1 ∧ Inv L K (halfR a g) (splitA L a X).2 := by
  obtain ⟨f, rfl, hf, hg⟩ := hX
  have hS : 0 < L.S a := by unfold Lay.S; rcases a with _ | _ | a <;> simp <;> positivity
  have hBa : L.B + L.m a ≤ L.V := by unfold Lay.m; rcases a with _ | _ | a <;> simpa
  have hF := L.F_eq a
  rw [hF] at hf
  obtain ⟨fL, fR, he, hbL, hbR, hd⟩ := splitG_spec L.V (L.S a) (L.m a) (L.H a) L.B f hV hS hBa hf
  unfold splitA
  rw [hF, he]
  refine ⟨⟨fL, by rw [hF], by rw [hF]; exact hbL, ?_⟩, ⟨fR, by rw [hF], by rw [hF]; exact hbR, ?_⟩⟩
  · intro s0 s1 s2 h0 h1 h2
    rcases a with _ | _ | a <;> simp only [Lay.m, Lay.H, Lay.S] at hd
    · refine le_trans (hg _ _ _ (half_I01 h0).1 h1 h2) ?_
      rw [bsum_ax0, bsum_ax0]
      refine sum_le_sum fun j hj => sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (wnn L h0 h1 h2 0 j k).1
      simp only [mem_range] at hj hk
      refine core_left L.m0 K (fun i => f (fl L i j k)) (fun i => fL (fl L i j k)) (fun i hi => ?_) h0.1 h0.2
      have := (hd 0 i (j * (L.m2 + 1) + k) (by omega) hi
        (by nlinarith)).1
      simp only [fl_ax0]
      exact this
    · refine le_trans (hg _ _ _ h0 (half_I01 h1).1 h2) ?_
      rw [bsum_ax1, bsum_ax1]
      refine sum_le_sum fun i hi => sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (wnn L h0 h1 h2 i 0 k).2.1
      simp only [mem_range] at hi hk
      refine core_left L.m1 K (fun j => f (fl L i j k)) (fun j => fL (fl L i j k)) (fun j hj => ?_) h1.1 h1.2
      have := (hd i j k (by omega) hj (by omega)).1
      simp only [fl_ax1]
      exact this
    · refine le_trans (hg _ _ _ h0 h1 (half_I01 h2).1) ?_
      rw [bsum_ax2, bsum_ax2]
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (wnn L h0 h1 h2 i j 0).2.2
      simp only [mem_range] at hi hj
      refine core_left L.m2 K (fun k => f (fl L i j k)) (fun k => fL (fl L i j k)) (fun k hk => ?_) h2.1 h2.2
      have := (hd (i * (L.m1 + 1) + j) k 0 (by nlinarith) hk (by omega)).1
      simp only [fl_ax2]
      exact this
  · intro s0 s1 s2 h0 h1 h2
    rcases a with _ | _ | a <;> simp only [Lay.m, Lay.H, Lay.S] at hd
    · refine le_trans (hg _ _ _ (half_I01 h0).2 h1 h2) ?_
      rw [bsum_ax0, bsum_ax0]
      refine sum_le_sum fun j hj => sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (wnn L h0 h1 h2 0 j k).1
      simp only [mem_range] at hj hk
      refine core_right L.m0 K (fun i => f (fl L i j k)) (fun i => fR (fl L i j k)) (fun i hi => ?_) h0.1 h0.2
      have := (hd 0 i (j * (L.m2 + 1) + k) (by omega) hi
        (by nlinarith)).2
      simp only [fl_ax0]
      exact this
    · refine le_trans (hg _ _ _ h0 (half_I01 h1).2 h2) ?_
      rw [bsum_ax1, bsum_ax1]
      refine sum_le_sum fun i hi => sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (wnn L h0 h1 h2 i 0 k).2.1
      simp only [mem_range] at hi hk
      refine core_right L.m1 K (fun j => f (fl L i j k)) (fun j => fR (fl L i j k)) (fun j hj => ?_) h1.1 h1.2
      have := (hd i j k (by omega) hj (by omega)).2
      simp only [fl_ax1]
      exact this
    · refine le_trans (hg _ _ _ h0 h1 (half_I01 h2).2) ?_
      rw [bsum_ax2, bsum_ax2]
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (wnn L h0 h1 h2 i j 0).2.2
      simp only [mem_range] at hi hj
      refine core_right L.m2 K (fun k => f (fl L i j k)) (fun k => fR (fl L i j k)) (fun k hk => ?_) h2.1 h2.2
      have := (hd (i * (L.m1 + 1) + j) k 0 (by nlinarith) hk (by omega)).2
      simp only [fl_ax2]
      exact this
theorem bb3_sum (L : Lay) (s0 s1 s2 : ℝ) :
    ∑ i ∈ range (L.m0 + 1), ∑ j ∈ range (L.m1 + 1), ∑ k ∈ range (L.m2 + 1),
      (bb L.m0 i s0 * bb L.m1 j s1 * bb L.m2 k s2) = 1 := by
  have : ∀ i ∈ range (L.m0 + 1), ∑ j ∈ range (L.m1 + 1), ∑ k ∈ range (L.m2 + 1),
      (bb L.m0 i s0 * bb L.m1 j s1 * bb L.m2 k s2) = bb L.m0 i s0 := by
    intro i _
    have : ∀ j ∈ range (L.m1 + 1), ∑ k ∈ range (L.m2 + 1), (bb L.m0 i s0 * bb L.m1 j s1 * bb L.m2 k s2)
        = bb L.m0 i s0 * bb L.m1 j s1 := by
      intro j _; rw [← mul_sum, bb_sum, mul_one]
    rw [sum_congr rfl this, ← mul_sum, bb_sum, mul_one]
  rw [sum_congr rfl this, bb_sum]
theorem bsum_comb (L : Lay) (KX KD : ℕ) (x d : ℕ → ℕ) (α β c : ℝ)
    (h : ∀ φ < L.F, α * ((x φ : ℝ) - KX) + β * ((d φ : ℝ) - KD) ≤ c)
    {s0 s1 s2 : ℝ} (h0 : I01 s0) (h1 : I01 s1) (h2 : I01 s2) :
    α * bsum L KX x s0 s1 s2 + β * bsum L KD d s0 s1 s2 ≤ c := by
  unfold bsum
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  calc _ ≤ ∑ i ∈ range (L.m0 + 1), ∑ j ∈ range (L.m1 + 1), ∑ k ∈ range (L.m2 + 1),
        c * (bb L.m0 i s0 * bb L.m1 j s1 * bb L.m2 k s2) := by
        refine sum_le_sum fun i hi => ?_
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun j hj => ?_
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun k hk => ?_
        simp only [mem_range] at hi hj hk
        have hw : 0 ≤ bb L.m0 i s0 * bb L.m1 j s1 * bb L.m2 k s2 :=
          mul_nonneg (mul_nonneg (bb_nonneg _ _ h0.1 h0.2) (bb_nonneg _ _ h1.1 h1.2)) (bb_nonneg _ _ h2.1 h2.2)
        have := mul_le_mul_of_nonneg_right (h _ (fl_lt L hi hj hk)) hw
        linarith
    _ = c * ∑ i ∈ range (L.m0 + 1), ∑ j ∈ range (L.m1 + 1), ∑ k ∈ range (L.m2 + 1),
        (bb L.m0 i s0 * bb L.m1 j s1 * bb L.m2 k s2) := by simp only [mul_sum]
    _ = c := by rw [bb3_sum, mul_one]
end LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
