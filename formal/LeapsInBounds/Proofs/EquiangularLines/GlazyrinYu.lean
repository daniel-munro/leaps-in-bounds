module

public import LeapsInBounds.Proofs.EquiangularLines.Defs
public import LeapsInBounds.Proofs.EquiangularLines.GerzonRelative
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Pure-Algebraic Gegenbauer Positivity and Glazyrin–Yu Theorem 6

Zero Haar integrals or measure theory:
- `gegenbauer_P1_sum_nonneg`: `∑ i j, ⟪u i, u j⟫ = ‖∑ i, u i‖^2 ≥ 0`.
- `gegenbauer_P3_sum_nonneg`: for unit vectors `u i ∈ ℝ^n` (`n ≥ 2`),
  `∑ i j, gegenbauerP3 n ⟪u i, u j⟫ ≥ 0` via the traceless symmetric 3-tensor `sym3Tensor`.
- `delsarte_P1_P3_bound`: If `1 + c1 * P_1^n(t) + c3 * P_3^n(t) ≤ 0` at `t ∈ {a, b}` with `c1, c3 ≥ 0`,
  then any `{a, b}`-spherical code in `ℝ^n` has size `≤ 1 + c1 + c3`.
- `pivot_projection_bound`: Any `m ≥ 1` equiangular lines in `ℝ^d` (`d ≥ 3`) at cosine `1/q` (`q > 1`)
  project onto `x_0^⊥ ≃ ℝ^{d-1}` as `m - 1` unit vectors with pairwise inner products in `{1/(q+1), -1/(q-1)}`,
  yielding `m ≤ 2 + c1 + c3`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.EquiangularLines

open RealInnerProductSpace BigOperators

/-- Normalized Gegenbauer `P_1^n(t) = t`. -/
def gegenbauerP1 (t : ℝ) : ℝ := t

/-- Normalized Gegenbauer `P_3^n(t) = ((n + 2) * t^3 - 3 * t) / (n - 1)` (`n ≥ 2`). -/
noncomputable def gegenbauerP3 (n : ℕ) (t : ℝ) : ℝ :=
  (((n : ℝ) + 2) * t ^ 3 - 3 * t) / ((n : ℝ) - 1)

lemma gegenbauerP1_one : gegenbauerP1 1 = 1 := by simp [gegenbauerP1]

lemma gegenbauerP3_one {n : ℕ} (hn : 2 ≤ n) : gegenbauerP3 n 1 = 1 := by
  have hne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  simp only [gegenbauerP3, one_pow, mul_one]
  field_simp [hne]
  ring

/-- `∑ i, ∑ j, ⟪u i, u j⟫ ≥ 0` for any vectors in `ℝ^n`. -/
theorem gegenbauer_P1_sum_nonneg {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n)) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, ⟪u i, u j⟫ := by
  have hsq : ∑ i : Fin N, ∑ j : Fin N, ⟪u i, u j⟫ = ‖∑ i : Fin N, u i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
  rw [hsq]
  exact sq_nonneg _

/-- Traceless symmetric 3-tensor `T a b c v` for `v ∈ ℝ^n`. -/
noncomputable def sym3Tensor {n : ℕ} (a b c : Fin n) (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  v a * v b * v c -
    (1 / ((n : ℝ) + 2)) *
      ((if a = b then v c else 0) + (if a = c then v b else 0) + (if b = c then v a else 0))

private noncomputable def L3 {n : ℕ} (a b c : Fin n) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (if a = b then w c else 0) + (if a = c then w b else 0) + (if b = c then w a else 0)

private lemma cubic_dot_L3 {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (u a * u b * u c) * L3 a b c v = 3 * ⟪u, v⟫ := by
  have hu2 : ∑ a : Fin n, u a ^ 2 = 1 := by
    have h : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have huv : ⟪u, v⟫ = ∑ a : Fin n, u a * v a := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have hstep : ∀ a b c : Fin n, (u a * u b * u c) * L3 a b c v =
      (if a = b then u a * u b * u c * v c else 0) +
      (if a = c then u a * u b * u c * v b else 0) +
      (if b = c then u a * u b * u c * v a else 0) := by
    intro a b c; dsimp [L3]; split_ifs <;> ring
  simp_rw [hstep, Finset.sum_add_distrib]
  have ha : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (if a = b then u a * u b * u c * v c else 0) = ⟪u, v⟫ := by
    calc
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (if a = b then u a * u b * u c * v c else 0)
          = ∑ a : Fin n, ∑ c : Fin n, (u a ^ 2 * (u c * v c)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            have : ∑ b : Fin n, (if a = b then u a * u b * u c * v c else 0) = u a ^ 2 * (u c * v c) := by
              have h1 : ∀ b : Fin n, (if a = b then u a * u b * u c * v c else 0) =
                  if b = a then u a ^ 2 * (u c * v c) else 0 := by
                intro b; by_cases h : b = a
                · subst h; simp; ring
                · simp [h, Ne.symm h]
              simp_rw [h1, Finset.sum_ite_eq']
              simp
            exact this
      _ = (∑ a : Fin n, u a ^ 2) * ∑ c : Fin n, u c * v c := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
      _ = ⟪u, v⟫ := by rw [hu2, one_mul, huv]
  have hb : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (if a = c then u a * u b * u c * v b else 0) = ⟪u, v⟫ := by
    calc
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (if a = c then u a * u b * u c * v b else 0)
          = ∑ a : Fin n, ∑ b : Fin n, (u a ^ 2 * (u b * v b)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            have h1 : ∀ c : Fin n, (if a = c then u a * u b * u c * v b else 0) =
                if c = a then u a ^ 2 * (u b * v b) else 0 := by
              intro c; by_cases h : c = a
              · subst h; simp; ring
              · simp [h, Ne.symm h]
            simp_rw [h1, Finset.sum_ite_eq']
            simp
      _ = (∑ a : Fin n, u a ^ 2) * ∑ b : Fin n, u b * v b := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
      _ = ⟪u, v⟫ := by rw [hu2, one_mul, huv]
  have hc : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (if b = c then u a * u b * u c * v a else 0) = ⟪u, v⟫ := by
    calc
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (if b = c then u a * u b * u c * v a else 0)
          = ∑ a : Fin n, ∑ b : Fin n, ((u a * v a) * u b ^ 2) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            have h1 : ∀ c : Fin n, (if b = c then u a * u b * u c * v a else 0) =
                if c = b then (u a * v a) * u b ^ 2 else 0 := by
              intro c; by_cases h : c = b
              · subst h; simp; ring
              · simp [h, Ne.symm h]
            simp_rw [h1, Finset.sum_ite_eq']
            simp
      _ = (∑ a : Fin n, u a * v a) * ∑ b : Fin n, u b ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
      _ = ⟪u, v⟫ := by rw [hu2, mul_one, huv]
  rw [ha, hb, hc]; ring

private lemma L3_dot_L3 {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, L3 a b c u * L3 a b c v =
      (3 * (n : ℝ) + 6) * ⟪u, v⟫ := by
  have huv : ⟪u, v⟫ = ∑ a : Fin n, u a * v a := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have hexp : ∀ a b c : Fin n, L3 a b c u * L3 a b c v =
      (if a = b then u c * v c else 0) + (if a = c then u b * v b else 0) + (if b = c then u a * v a else 0) +
      ((if a = b ∧ a = c then u c * v b else 0) + (if a = b ∧ b = c then u c * v a else 0) +
       (if a = c ∧ a = b then u b * v c else 0) + (if a = c ∧ b = c then u b * v a else 0) +
       (if b = c ∧ a = b then u a * v c else 0) + (if b = c ∧ a = c then u a * v b else 0)) := by
    intro a b c
    dsimp [L3]
    by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c <;> simp_all
    ring
  · simp_rw [hexp, Finset.sum_add_distrib]
    have d1 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (if a = b then u c * v c else 0) = (n : ℝ) * ⟪u, v⟫ := by
      have : ∀ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (if a = b then u c * v c else 0) = ⟪u, v⟫ := by
        intro a
        rw [Finset.sum_comm]
        have hsub : ∀ c : Fin n, ∑ b : Fin n, (if a = b then u c * v c else 0) = u c * v c := by
          intro c
          have h1 : ∀ b : Fin n, (if a = b then u c * v c else 0) = if b = a then u c * v c else 0 := by
            intro b; simp [eq_comm]
          simp_rw [h1, Finset.sum_ite_eq']
          simp
        simp_rw [hsub, huv]
      simp [huv]
    have d2 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (if a = c then u b * v b else 0) = (n : ℝ) * ⟪u, v⟫ := by
      have : ∀ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (if a = c then u b * v b else 0) = ⟪u, v⟫ := by
        intro a
        have hsub : ∀ b : Fin n, ∑ c : Fin n, (if a = c then u b * v b else 0) = u b * v b := by
          intro b
          have h1 : ∀ c : Fin n, (if a = c then u b * v b else 0) = if c = a then u b * v b else 0 := by
            intro c; simp [eq_comm]
          simp_rw [h1, Finset.sum_ite_eq']
          simp
        simp_rw [hsub, huv]
      simp [huv]
    have d3 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (if b = c then u a * v a else 0) = (n : ℝ) * ⟪u, v⟫ := by
      have : ∀ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (if b = c then u a * v a else 0) = (n : ℝ) * (u a * v a) := by
        intro a
        have hsub : ∀ b : Fin n, ∑ c : Fin n, (if b = c then u a * v a else 0) = u a * v a := by
          intro b
          have h1 : ∀ c : Fin n, (if b = c then u a * v a else 0) = if c = b then u a * v a else 0 := by
            intro c; simp [eq_comm]
          simp_rw [h1, Finset.sum_ite_eq']
          simp
        simp [hsub]
      simp_rw [this, ← Finset.mul_sum, huv]
    have c_diag : ∀ (f : Fin n → Fin n → Fin n → ℝ),
        (∀ a b c, f a b c = if a = b ∧ b = c then u a * v a else 0) →
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, f a b c = ⟪u, v⟫ := by
      intro f hf
      simp_rw [hf]
      rw [huv]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hb : ∀ b : Fin n, ∑ c : Fin n, (if a = b ∧ b = c then u a * v a else 0) =
          if b = a then u a * v a else 0 := by
        intro b
        by_cases hba : b = a
        · subst hba; simp
        · have hne : ∀ c : Fin n, ¬ (a = b ∧ b = c) := fun c ⟨h1, _⟩ => hba h1.symm
          simp [hba, hne]
      simp_rw [hb, Finset.sum_ite_eq']
      simp
    have c1 := c_diag (fun a b c => if a = b ∧ a = c then u c * v b else 0) fun a b c => by
      by_cases h : a = b ∧ b = c
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (a = b ∧ a = c) := fun ⟨h1, h2⟩ => h ⟨h1, h1.symm.trans h2⟩
        simp [h, h']
    have c2 := c_diag (fun a b c => if a = b ∧ b = c then u c * v a else 0) fun a b c => by
      by_cases h : a = b ∧ b = c
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp [h]
    have c3 := c_diag (fun a b c => if a = c ∧ a = b then u b * v c else 0) fun a b c => by
      by_cases h : a = b ∧ b = c
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (a = c ∧ a = b) := fun ⟨h1, h2⟩ => h ⟨h2, h2.symm.trans h1⟩
        simp [h, h']
    have c4 := c_diag (fun a b c => if a = c ∧ b = c then u b * v a else 0) fun a b c => by
      by_cases h : a = b ∧ b = c
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (a = c ∧ b = c) := fun ⟨h1, h2⟩ => h ⟨h1.trans h2.symm, h2⟩
        simp [h, h']
    have c5 := c_diag (fun a b c => if b = c ∧ a = b then u a * v c else 0) fun a b c => by
      by_cases h : a = b ∧ b = c
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (b = c ∧ a = b) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
        simp [h, h']
    have c6 := c_diag (fun a b c => if b = c ∧ a = c then u a * v b else 0) fun a b c => by
      by_cases h : a = b ∧ b = c
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (b = c ∧ a = c) := fun ⟨h1, h2⟩ => h ⟨h2.trans h1.symm, h1⟩
        simp [h, h']
    rw [d1, d2, d3, c1, c2, c3, c4, c5, c6]
    ring

/-- Key finite-sum identity: for unit vectors `u, v ∈ ℝ^n`,
`∑ a b c, T a b c u * T a b c v = ⟪u, v⟫^3 - (3 / (n + 2)) * ⟪u, v⟫`. -/
lemma sym3Tensor_inner {n : ℕ} (u v : EuclideanSpace ℝ (Fin n))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, sym3Tensor a b c u * sym3Tensor a b c v =
      ⟪u, v⟫ ^ 3 - (3 / ((n : ℝ) + 2)) * ⟪u, v⟫ := by
  have hne : (n : ℝ) + 2 ≠ 0 := by positivity
  have huv : ⟪u, v⟫ = ∑ a : Fin n, u a * v a := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have h1 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (u a * u b * u c) * (v a * v b * v c) =
      ⟪u, v⟫ ^ 3 := by
    rw [huv, pow_three]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  have h2 := cubic_dot_L3 u v hu
  have h3 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, L3 a b c u * (v a * v b * v c) = 3 * ⟪u, v⟫ := by
    have h := cubic_dot_L3 v u hv
    rw [real_inner_comm] at h
    simpa [mul_comm] using h
  have h4 := L3_dot_L3 u v
  have hexp : ∀ a b c : Fin n, sym3Tensor a b c u * sym3Tensor a b c v =
      (u a * u b * u c) * (v a * v b * v c) -
      (1 / ((n : ℝ) + 2)) * ((u a * u b * u c) * L3 a b c v + L3 a b c u * (v a * v b * v c)) +
      (1 / ((n : ℝ) + 2)) ^ 2 * (L3 a b c u * L3 a b c v) := by
    intro a b c; dsimp [sym3Tensor, L3]; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hpull1 : ∀ (c : ℝ) (g : Fin n → Fin n → Fin n → ℝ),
      ∑ a : Fin n, ∑ b : Fin n, ∑ x : Fin n, c * g a b x =
      c * ∑ a : Fin n, ∑ b : Fin n, ∑ x : Fin n, g a b x := by
    intro c g
    simp_rw [← Finset.mul_sum]
  rw [hpull1, hpull1, h1]
  simp_rw [Finset.sum_add_distrib]
  rw [h2, h3, h4]
  field_simp [hne]
  ring

/-- `∑ i j, gegenbauerP3 n ⟪u i, u j⟫ ≥ 0` for unit vectors `u i ∈ ℝ^n` (`n ≥ 2`). -/
theorem gegenbauer_P3_sum_nonneg {n N : ℕ} (hn : 2 ≤ n) (u : Fin N → EuclideanSpace ℝ (Fin n))
    (hnorm : ∀ i, ‖u i‖ = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, gegenbauerP3 n ⟪u i, u j⟫ := by
  have hnn : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (∑ i : Fin N, sym3Tensor a b c (u i)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have heq : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (∑ i : Fin N, sym3Tensor a b c (u i)) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, (⟪u i, u j⟫ ^ 3 - (3 / ((n : ℝ) + 2)) * ⟪u i, u j⟫) := by
    have hsq : ∀ a b c : Fin n, (∑ i : Fin N, sym3Tensor a b c (u i)) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, sym3Tensor a b c (u i) * sym3Tensor a b c (u j) := by
      intro a b c; rw [sq, Finset.sum_mul_sum]
    simp_rw [hsq]
    -- Swap (a,b,c) with (i,j)
    calc
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ i : Fin N, ∑ j : Fin N,
          sym3Tensor a b c (u i) * sym3Tensor a b c (u j)
          = ∑ i : Fin N, ∑ j : Fin N, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              sym3Tensor a b c (u i) * sym3Tensor a b c (u j) := by
            -- swap c with (i,j), b with (i,j), a with (i,j)
            have hc : ∀ a b : Fin n,
                ∑ c : Fin n, ∑ i : Fin N, ∑ j : Fin N, sym3Tensor a b c (u i) * sym3Tensor a b c (u j) =
                ∑ i : Fin N, ∑ j : Fin N, ∑ c : Fin n, sym3Tensor a b c (u i) * sym3Tensor a b c (u j) := by
              intro a b
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
            simp_rw [hc]
            have hb : ∀ a : Fin n,
                ∑ b : Fin n, ∑ i : Fin N, ∑ j : Fin N, ∑ c : Fin n, sym3Tensor a b c (u i) * sym3Tensor a b c (u j) =
                ∑ i : Fin N, ∑ j : Fin N, ∑ b : Fin n, ∑ c : Fin n, sym3Tensor a b c (u i) * sym3Tensor a b c (u j) := by
              intro a
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
            simp_rw [hb]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin N, (⟪u i, u j⟫ ^ 3 - (3 / ((n : ℝ) + 2)) * ⟪u i, u j⟫) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              sym3Tensor_inner (u i) (u j) (hnorm i) (hnorm j)
  have hfac : ∑ i : Fin N, ∑ j : Fin N, gegenbauerP3 n ⟪u i, u j⟫ =
      (((n : ℝ) + 2) / ((n : ℝ) - 1)) *
        ∑ i : Fin N, ∑ j : Fin N, (⟪u i, u j⟫ ^ 3 - (3 / ((n : ℝ) + 2)) * ⟪u i, u j⟫) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    simp only [gegenbauerP3]
    field_simp [hn1, hn2]
  rw [hfac, ← heq]
  have hc_pos : 0 ≤ ((n : ℝ) + 2) / ((n : ℝ) - 1) := by
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    positivity
  exact mul_nonneg hc_pos hnn

/-- Delsarte `{a, b}`-code bound from `P_1^n` and `P_3^n`. -/
theorem delsarte_P1_P3_bound {n N : ℕ} (hn : 2 ≤ n) {a b c1 c3 : ℝ}
    (hc1 : 0 ≤ c1) (hc3 : 0 ≤ c3)
    (ha : 1 + c1 * gegenbauerP1 a + c3 * gegenbauerP3 n a ≤ 0)
    (hb : 1 + c1 * gegenbauerP1 b + c3 * gegenbauerP3 n b ≤ 0)
    (u : Fin N → EuclideanSpace ℝ (Fin n)) (hnorm : ∀ i, ‖u i‖ = 1)
    (hip : ∀ i j : Fin N, i ≠ j → ⟪u i, u j⟫ = a ∨ ⟪u i, u j⟫ = b) :
    (N : ℝ) ≤ 1 + c1 + c3 := by
  by_cases hN : N = 0
  · subst hN; simp; linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  let F (t : ℝ) : ℝ := 1 + c1 * gegenbauerP1 t + c3 * gegenbauerP3 n t
  have hF1 : F 1 = 1 + c1 + c3 := by
    simp [F, gegenbauerP1_one, gegenbauerP3_one hn]
  have hsum_ge : (N : ℝ) ^ 2 ≤ ∑ i : Fin N, ∑ j : Fin N, F ⟪u i, u j⟫ := by
    have h1 : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, gegenbauerP1 ⟪u i, u j⟫ := gegenbauer_P1_sum_nonneg u
    have h3 := gegenbauer_P3_sum_nonneg hn u hnorm
    have hexp : ∑ i : Fin N, ∑ j : Fin N, F ⟪u i, u j⟫ =
        (N : ℝ) ^ 2 + c1 * ∑ i : Fin N, ∑ j : Fin N, gegenbauerP1 ⟪u i, u j⟫ +
        c3 * ∑ i : Fin N, ∑ j : Fin N, gegenbauerP3 n ⟪u i, u j⟫ := by
      simp only [F, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [hexp]
    nlinarith
  have hsum_le : ∑ i : Fin N, ∑ j : Fin N, F ⟪u i, u j⟫ ≤ (N : ℝ) * (1 + c1 + c3) := by
    have hterm : ∀ i j : Fin N, F ⟪u i, u j⟫ ≤ if i = j then 1 + c1 + c3 else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        have hii : ⟪u i, u i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm i]; norm_num
        rw [hii, hF1]
        simp
      · simp only [hij, ↓reduceIte]
        rcases hip i j hij with h | h <;> rw [h] <;> assumption
    calc
      ∑ i : Fin N, ∑ j : Fin N, F ⟪u i, u j⟫
          ≤ ∑ i : Fin N, ∑ j : Fin N, (if i = j then (1 + c1 + c3 : ℝ) else 0) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = (N : ℝ) * (1 + c1 + c3) := by
            have hrow : ∀ i : Fin N, ∑ j : Fin N, (if i = j then (1 + c1 + c3 : ℝ) else 0) = 1 + c1 + c3 :=
              fun i => by simp
            simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith

/-- Zero-padding isometric embedding `ℝ^d → ℝ^{d'}` for `d ≤ d'`. -/
def embedVec {d d' : ℕ} (_hd : d ≤ d') (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d') :=
  WithLp.equiv 2 (Fin d' → ℝ) |>.symm fun j =>
    if hj : j.1 < d then v ⟨j.1, hj⟩ else 0

lemma embedVec_inner {d d' : ℕ} (hd : d ≤ d') (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪embedVec hd u, embedVec hd v⟫ = ⟪u, v⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, embedVec]
  change ∑ j : Fin d', (if hj : j.1 < d then v ⟨j.1, hj⟩ else 0) *
      (if hj : j.1 < d then u ⟨j.1, hj⟩ else 0) = ∑ i : Fin d, v i * u i
  have hsplit : ∑ j : Fin d', (if hj : j.1 < d then v ⟨j.1, hj⟩ else 0) *
      (if hj : j.1 < d then u ⟨j.1, hj⟩ else 0) =
      ∑ j : Fin d', if hj : j.1 < d then u ⟨j.1, hj⟩ * v ⟨j.1, hj⟩ else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  let e : Fin (d + (d' - d)) ≃ Fin d' := finCongr (Nat.add_sub_of_le hd)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  have h1 : ∑ i : Fin d, (if hj : (e (Fin.castAdd (d' - d) i)).1 < d then
      u ⟨(e (Fin.castAdd (d' - d) i)).1, hj⟩ * v ⟨(e (Fin.castAdd (d' - d) i)).1, hj⟩ else 0) =
      ∑ i : Fin d, v i * u i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (e (Fin.castAdd (d' - d) i)).1 = i.1 := rfl
    simp [hi, i.2, mul_comm]
  have h2 : ∑ j : Fin (d' - d), (if hj : (e (Fin.natAdd d j)).1 < d then
      u ⟨(e (Fin.natAdd d j)).1, hj⟩ * v ⟨(e (Fin.natAdd d j)).1, hj⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj' : ¬ ((e (Fin.natAdd d j)).1 < d) := by
      change ¬ (d + j.1 < d); omega
    simp [hj']
  rw [h1, h2, add_zero]

private lemma norm_sq_eq_one_iff_aux {E : Type*} [NormedAddCommGroup E] (v : E) :
    ‖v‖ = 1 ↔ ‖v‖ ^ 2 = 1 := by
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have hnn : 0 ≤ ‖v‖ := norm_nonneg v
    nlinarith

lemma embedVec_isEquiangularWith {d d' m : ℕ} (hd : d ≤ d') {a : ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin d)} (hx : IsEquiangularWith a x) :
    IsEquiangularWith a (fun i => embedVec hd (x i)) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [norm_sq_eq_one_iff_aux]
    rw [← real_inner_self_eq_norm_sq, embedVec_inner, real_inner_self_eq_norm_sq, hx.1 i]
    norm_num
  · rw [embedVec_inner]; exact hx.2 i j hij

/-- Pivot projection bound: projecting `N` remaining equiangular lines onto `(span {x 0})ᗮ`
and applying `delsarte_P1_P3_bound` in `ℝ^{d - 1}`. -/
theorem pivot_projection_bound {d N : ℕ} (hd : 3 ≤ d) {a c1 c3 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hc1 : 0 ≤ c1) (hc3 : 0 ≤ c3)
    (hpos : 1 + c1 * gegenbauerP1 (a / (1 + a)) + c3 * gegenbauerP3 (d - 1) (a / (1 + a)) ≤ 0)
    (hneg : 1 + c1 * gegenbauerP1 (-a / (1 - a)) + c3 * gegenbauerP3 (d - 1) (-a / (1 - a)) ≤ 0)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (hx : IsEquiangularWith a x) :
    (N : ℝ) ≤ 1 + c1 + c3 := by
  let p := x 0
  have hp_norm : ‖p‖ = 1 := hx.1 0
  have hp_ne : p ≠ 0 := by intro h; rw [h, norm_zero] at hp_norm; norm_num at hp_norm
  have hp_sq : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp_norm]; norm_num
  let S := Submodule.span ℝ ({p} : Set (EuclideanSpace ℝ (Fin d)))
  let K := Sᗮ
  have hfin : Module.finrank ℝ K = d - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    have hS : Module.finrank ℝ S = 1 := finrank_span_singleton hp_ne
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    rw [hS, hE] at hsum
    exact Nat.eq_sub_of_add_eq' hsum
  have hn : 2 ≤ Module.finrank ℝ K := by rw [hfin]; omega
  let b := stdOrthonormalBasis ℝ K
  let r : ℝ := Real.sqrt (1 - a ^ 2)
  have h1a2 : 0 < 1 - a ^ 2 := by nlinarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1a2
  have hr_sq : r ^ 2 = 1 - a ^ 2 := Real.sq_sqrt h1a2.le
  let y (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
    (if 0 ≤ ⟪x i.succ, p⟫ then (1 : ℝ) else -1) • x i.succ
  have hy_norm : ∀ i : Fin N, ‖y i‖ = 1 := by
    intro i
    dsimp [y]
    rw [norm_smul, hx.1 i.succ, mul_one]
    split_ifs <;> norm_num
  have hy_p : ∀ i : Fin N, ⟪y i, p⟫ = a := by
    intro i
    have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
    have habs := hx.2 i.succ 0 hne
    dsimp [y]
    rw [inner_smul_left]
    rcases abs_eq ha0.le |>.mp habs with h | h
    · have hle : 0 ≤ ⟪x i.succ, p⟫ := by linarith
      simp [hle]
      exact h
    · have hlt : ¬ (0 ≤ ⟪x i.succ, p⟫) := by linarith
      simp [hlt]
      linarith
  have hy_mem : ∀ i : Fin N, y i - a • p ∈ K := by
    intro i
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [Submodule.mem_span_singleton] at hv
    rcases hv with ⟨t, rfl⟩
    rw [inner_smul_left, real_inner_comm, inner_sub_left]
    have h1 : ⟪y i, p⟫ = a := hy_p i
    have h2 : ⟪a • p, p⟫ = a := by rw [inner_smul_left, hp_sq]; simp
    rw [h1, h2]
    simp
  let z (i : Fin N) : K := (1 / r) • ⟨y i - a • p, hy_mem i⟩
  have hz_inner : ∀ i j : Fin N, ⟪z i, z j⟫ = (⟪y i, y j⟫ - a ^ 2) / (1 - a ^ 2) := by
    intro i j
    dsimp [z]
    rw [inner_smul_left, inner_smul_right]
    change (1 / r) * ((1 / r) * ⟪y i - a • p, y j - a • p⟫) = _
    have hsub : ⟪y i - a • p, y j - a • p⟫ = ⟪y i, y j⟫ - a ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      rw [inner_smul_right (y i) p a, inner_smul_left p (y j) a,
        inner_smul_left p (a • p) a, inner_smul_right p p a]
      have hpj : ⟪p, y j⟫ = a := by rw [real_inner_comm, hy_p j]
      rw [hy_p i, hpj, hp_sq]
      simp only [starRingEnd_apply, star_trivial]
      ring
    rw [hsub]
    have hr2 : r * r = 1 - a ^ 2 := by rw [← sq, hr_sq]
    field_simp [hr_pos.ne', h1a2.ne']
    rw [← hr2]
    ring
  let u (i : Fin N) : EuclideanSpace ℝ (Fin (Module.finrank ℝ K)) := b.repr (z i)
  have hu_norm : ∀ i : Fin N, ‖u i‖ = 1 := by
    intro i
    rw [norm_sq_eq_one_iff_aux, ← real_inner_self_eq_norm_sq]
    dsimp [u]
    rw [b.repr.inner_map_map, hz_inner i i]
    have hii : ⟪y i, y i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy_norm i]; norm_num
    rw [hii]
    field_simp [h1a2.ne']
  have hu_ip : ∀ i j : Fin N, i ≠ j →
      ⟪u i, u j⟫ = a / (1 + a) ∨ ⟪u i, u j⟫ = -a / (1 - a) := by
    intro i j hij
    dsimp [u]
    rw [b.repr.inner_map_map, hz_inner i j]
    have hne : i.succ ≠ j.succ := fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
    have habs : |⟪y i, y j⟫| = a := by
      dsimp [y]
      rw [inner_smul_left, inner_smul_right, abs_mul, abs_mul]
      simp only [starRingEnd_apply, star_trivial]
      have hs : ∀ b : Prop, ∀ [Decidable b], |if b then (1 : ℝ) else -1| = 1 := by
        intro b _; split_ifs <;> norm_num
      rw [hs, hs, one_mul, one_mul]
      exact hx.2 i.succ j.succ hne
    have h1pa : 1 + a ≠ 0 := by linarith
    have h1ma : 1 - a ≠ 0 := by linarith
    rcases abs_eq ha0.le |>.mp habs with h | h
    · left; rw [h]; field_simp [h1a2.ne', h1pa]; ring
    · right; rw [h]; field_simp [h1a2.ne', h1ma]; ring
  rw [← hfin] at hpos hneg
  exact delsarte_P1_P3_bound hn hc1 hc3 hpos hneg u hu_norm hu_ip

/-- Glazyrin–Yu (2018) Theorem 2 plateau bound: for `q ≥ 3` and `3 ≤ d ≤ 3*q^2 - 16`,
`N_{1/q}(d) ≤ (q^2 - 2) * (q^2 - 1) / 2`. -/
theorem glazyrin_yu_plateau {q d : ℕ} (hq : 3 ≤ q) (hd3 : 3 ≤ d) (hd : d ≤ 3 * q ^ 2 - 16) :
    FixedAngleUpperBound (1 / (q : ℝ)) d ((q ^ 2 - 2) * (q ^ 2 - 1) / 2) := by
  intro m x hx
  by_cases hm : m = 0
  · subst hm; simp
  let d' : ℕ := 3 * q ^ 2 - 16
  have hd'3 : 3 ≤ d' := by
    have : 9 ≤ q ^ 2 := by nlinarith
    omega
  let x' : Fin ((m - 1) + 1) → EuclideanSpace ℝ (Fin d') :=
    fun i => embedVec hd (x ⟨i.1, by omega⟩)
  have hx' : IsEquiangularWith (1 / (q : ℝ)) x' := by
    refine ⟨fun i => (embedVec_isEquiangularWith hd hx).1 ⟨i.1, by omega⟩,
      fun i j hij => ?_⟩
    exact (embedVec_isEquiangularWith hd hx).2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (by
      intro h; apply hij; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
  have hq_real : (3 : ℝ) ≤ q := Nat.cast_le.mpr hq
  have hq_pos : (0 : ℝ) < q := by linarith
  have hq2_gt6 : (0 : ℝ) < (q : ℝ) ^ 2 - 6 := by nlinarith
  have hq2_gt5 : (0 : ℝ) < (q : ℝ) ^ 2 - 5 := by nlinarith
  have ha0 : (0 : ℝ) < 1 / (q : ℝ) := by positivity
  have ha1 : (1 : ℝ) / (q : ℝ) < 1 := by rw [div_lt_one hq_pos]; linarith
  let c1 : ℝ := 8 / ((q : ℝ) ^ 2 - 5)
  let c3 : ℝ := ((q : ℝ) ^ 2 - 6) * ((q : ℝ) + 1) ^ 2 * ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 - 5))
  have hc1 : 0 ≤ c1 := by positivity
  have hc3 : 0 ≤ c3 := by
    have : 0 ≤ (q : ℝ) - 1 := by linarith
    positivity
  have hd'_cast : ((d' - 1 : ℕ) : ℝ) = 3 * (q : ℝ) ^ 2 - 17 := by
    have : 17 ≤ 3 * q ^ 2 := by nlinarith
    have hd'_eq : d' - 1 = 3 * q ^ 2 - 17 := by dsimp [d']; omega
    rw [hd'_eq, Nat.cast_sub this]
    push_cast; ring
  have hpos : 1 + c1 * gegenbauerP1 ((1 / (q : ℝ)) / (1 + 1 / (q : ℝ))) +
      c3 * gegenbauerP3 (d' - 1) ((1 / (q : ℝ)) / (1 + 1 / (q : ℝ))) ≤ 0 := by
    have hsimp : (1 / (q : ℝ)) / (1 + 1 / (q : ℝ)) = 1 / ((q : ℝ) + 1) := by
      field_simp [hq_pos.ne']
    rw [hsimp]
    simp only [gegenbauerP1, gegenbauerP3, hd'_cast, c1, c3]
    rw [show 3 * (q : ℝ) ^ 2 - 17 - 1 = 3 * ((q : ℝ) ^ 2 - 6) by ring,
      show 3 * (q : ℝ) ^ 2 - 17 + 2 = 3 * ((q : ℝ) ^ 2 - 5) by ring]
    have h3 : (q : ℝ) + 1 ≠ 0 := by linarith
    refine le_of_eq ?_
    field_simp [hq2_gt5.ne', hq2_gt6.ne', h3]
    ring
  have hneg : 1 + c1 * gegenbauerP1 (-(1 / (q : ℝ)) / (1 - 1 / (q : ℝ))) +
      c3 * gegenbauerP3 (d' - 1) (-(1 / (q : ℝ)) / (1 - 1 / (q : ℝ))) ≤ 0 := by
    have hsimp : -(1 / (q : ℝ)) / (1 - 1 / (q : ℝ)) = -1 / ((q : ℝ) - 1) := by
      field_simp [hq_pos.ne']
    rw [hsimp]
    simp only [gegenbauerP1, gegenbauerP3, hd'_cast, c1, c3]
    rw [show 3 * (q : ℝ) ^ 2 - 17 - 1 = 3 * ((q : ℝ) ^ 2 - 6) by ring,
      show 3 * (q : ℝ) ^ 2 - 17 + 2 = 3 * ((q : ℝ) ^ 2 - 5) by ring]
    have h4 : (q : ℝ) - 1 ≠ 0 := by linarith
    refine le_of_eq ?_
    field_simp [hq2_gt5.ne', hq2_gt6.ne', h4]
    ring
  have hbound := pivot_projection_bound hd'3 ha0 ha1 hc1 hc3 hpos hneg x' hx'
  have hsum : 1 + c1 + c3 = ((q : ℝ) ^ 4 - 3 * (q : ℝ) ^ 2) / 2 := by
    dsimp [c1, c3]
    field_simp [hq2_gt5.ne']
    ring
  rw [hsum] at hbound
  have hm_real : (m : ℝ) ≤ ((q : ℝ) ^ 2 - 2) * ((q : ℝ) ^ 2 - 1) / 2 := by
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.pos_of_ne_zero hm)]; push_cast; ring
    linarith
  have hdiv : 2 ∣ (q ^ 2 - 2) * (q ^ 2 - 1) := by
    rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨(2 * k ^ 2 - 1) * ((k + k) ^ 2 - 1), ?_⟩
      have hk : 1 ≤ 2 * k ^ 2 := by nlinarith
      zify [hk]
      have : 2 ≤ (k + k) ^ 2 := by nlinarith
      zify [this]
      ring
    · refine ⟨((2 * k + 1) ^ 2 - 2) * (2 * k ^ 2 + 2 * k), ?_⟩
      have hk2 : 2 ≤ (2 * k + 1) ^ 2 := by nlinarith
      have hk1 : 1 ≤ (2 * k + 1) ^ 2 := by nlinarith
      zify [hk2, hk1]
      ring
  have hnat_cast : (((q ^ 2 - 2) * (q ^ 2 - 1) / 2 : ℕ) : ℝ) =
      ((q : ℝ) ^ 2 - 2) * ((q : ℝ) ^ 2 - 1) / 2 := by
    rw [Nat.cast_div hdiv (by norm_num)]
    have h2le : 2 ≤ q ^ 2 := by nlinarith
    have h1le : 1 ≤ q ^ 2 := by nlinarith
    rw [Nat.cast_mul, Nat.cast_sub h2le, Nat.cast_sub h1le]
    push_cast; ring
  exact Nat.cast_le.mp (hm_real.trans_eq hnat_cast.symm)

/-- Helper: projecting unit vectors `y i` with constant inner product `c` (`|c| < 1`)
against a unit vector `p ∈ ℝ^d` (`2 ≤ d`) onto `(span {p})ᗮ ≃ ℝ^{d - 1}`. -/
lemma derived_spherical_set {d k : ℕ} (_hd : 2 ≤ d) {c : ℝ} (hc : c ^ 2 < 1)
    (p : EuclideanSpace ℝ (Fin d)) (hp : ‖p‖ = 1)
    (y : Fin k → EuclideanSpace ℝ (Fin d)) (hy : ∀ i, ‖y i‖ = 1) (hyp : ∀ i, ⟪y i, p⟫ = c) :
    ∃ (n : ℕ) (u : Fin k → EuclideanSpace ℝ (Fin n)),
      n = d - 1 ∧ (∀ i, ‖u i‖ = 1) ∧
      (∀ i j, ⟪u i, u j⟫ = (⟪y i, y j⟫ - c ^ 2) / (1 - c ^ 2)) := by
  have hp_ne : p ≠ 0 := by intro h; rw [h, norm_zero] at hp; norm_num at hp
  have hp_sq : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  let S := Submodule.span ℝ ({p} : Set (EuclideanSpace ℝ (Fin d)))
  let K := Sᗮ
  have hfin : Module.finrank ℝ K = d - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    have hS : Module.finrank ℝ S = 1 := finrank_span_singleton hp_ne
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    rw [hS, hE] at hsum
    exact Nat.eq_sub_of_add_eq' hsum
  let b := stdOrthonormalBasis ℝ K
  let r : ℝ := Real.sqrt (1 - c ^ 2)
  have h1c2 : 0 < 1 - c ^ 2 := by linarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1c2
  have hr_sq : r ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1c2.le
  have hy_mem : ∀ i : Fin k, y i - c • p ∈ K := by
    intro i
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [Submodule.mem_span_singleton] at hv
    rcases hv with ⟨t, rfl⟩
    rw [inner_smul_left, real_inner_comm, inner_sub_left]
    have h1 : ⟪y i, p⟫ = c := hyp i
    have h2 : ⟪c • p, p⟫ = c := by rw [inner_smul_left, hp_sq]; simp
    rw [h1, h2]
    simp
  let z (i : Fin k) : K := (1 / r) • ⟨y i - c • p, hy_mem i⟩
  have hz_inner : ∀ i j : Fin k, ⟪z i, z j⟫ = (⟪y i, y j⟫ - c ^ 2) / (1 - c ^ 2) := by
    intro i j
    dsimp [z]
    rw [inner_smul_left, inner_smul_right]
    change (1 / r) * ((1 / r) * ⟪y i - c • p, y j - c • p⟫) = _
    have hsub : ⟪y i - c • p, y j - c • p⟫ = ⟪y i, y j⟫ - c ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      rw [inner_smul_right (y i) p c, inner_smul_left p (y j) c,
        inner_smul_left p (c • p) c, inner_smul_right p p c]
      have hpj : ⟪p, y j⟫ = c := by rw [real_inner_comm, hyp j]
      rw [hyp i, hpj, hp_sq]
      simp only [starRingEnd_apply, star_trivial]
      ring
    rw [hsub]
    have hr2 : r * r = 1 - c ^ 2 := by rw [← sq, hr_sq]
    field_simp [hr_pos.ne', h1c2.ne']
    rw [← hr2]
    ring
  refine ⟨Module.finrank ℝ K, fun i => b.repr (z i), hfin, fun i => ?_, fun i j => ?_⟩
  · rw [norm_sq_eq_one_iff_aux, ← real_inner_self_eq_norm_sq, b.repr.inner_map_map, hz_inner i i]
    have hii : ⟪y i, y i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy i]; norm_num
    rw [hii]
    field_simp [h1c2.ne']
  · rw [b.repr.inner_map_map, hz_inner i j]

/-- Glazyrin–Yu / Delsarte `P_2` bound for spherical two-distance sets in `ℝ^n`:
if `u : Fin N → ℝ^n` (`1 ≤ n`) are unit vectors with pairwise inner products in `{α, β}`
and `0 ≤ (1 - α) * (1 - β)`, then
`N * ((1 - α) * (1 - β) - (n - 1) / n) ≤ (n + 1) * ((1 - α) * (1 - β))`. -/
theorem two_distance_P2_bound {n N : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    (h0 : 0 ≤ (1 - α) * (1 - β))
    (u : Fin N → EuclideanSpace ℝ (Fin n)) (hnorm : ∀ i, ‖u i‖ = 1)
    (hip : ∀ i j : Fin N, i ≠ j → ⟪u i, u j⟫ = α ∨ ⟪u i, u j⟫ = β) :
    (N : ℝ) * ((1 - α) * (1 - β) - ((n : ℝ) - 1) / (n : ℝ)) ≤
      ((n : ℝ) + 1) * ((1 - α) * (1 - β)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
    { toFun := fun v => (∑ i : Fin N, v i, ∑ i : Fin N, v i • u i)
      map_add' := fun v w => by
        ext <;> simp [Finset.sum_add_distrib, add_smul]
      map_smul' := fun c v => by
        ext <;> simp [Finset.mul_sum, Finset.smul_sum, smul_smul] }
  let S := LinearMap.ker L
  let k := Module.finrank ℝ S
  have hrank : (N : ℝ) - ((n : ℝ) + 1) ≤ (k : ℝ) := by
    have hsum := LinearMap.finrank_range_add_finrank_ker L
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
    have hR : Module.finrank ℝ (LinearMap.range L) ≤ n + 1 := by
      have h1 : Module.finrank ℝ (LinearMap.range L) ≤
          Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin n)) := Submodule.finrank_le _
      have h2 : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin n)) = n + 1 := by
        rw [Module.finrank_prod, Module.finrank_self ℝ, finrank_euclideanSpace_fin]
        ring
      omega
    rw [hE] at hsum
    have hk_eq : k = Module.finrank ℝ L.ker := rfl
    have hN : N ≤ (n + 1) + k := by omega
    have hN_real : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + (k : ℝ) := by exact_mod_cast hN
    push_cast at hN_real
    linarith
  let b := stdOrthonormalBasis ℝ S
  let e (r : Fin k) : EuclideanSpace ℝ (Fin N) := (b r : EuclideanSpace ℝ (Fin N))
  have he_ortho : ∀ r s : Fin k, ⟪e r, e s⟫ = if r = s then 1 else 0 := by
    intro r s
    change ⟪b r, b s⟫ = if r = s then 1 else 0
    exact orthonormal_iff_ite.mp b.orthonormal r s
  have he_sum : ∀ r : Fin k, ∑ i : Fin N, e r i = 0 := by
    intro r
    have hmem : L (e r) = 0 := (b r).2
    exact congrArg Prod.fst hmem
  have he_vec : ∀ r : Fin k, ∑ i : Fin N, e r i • u i = 0 := by
    intro r
    have hmem : L (e r) = 0 := (b r).2
    exact congrArg Prod.snd hmem
  have hbessel : ∀ v : EuclideanSpace ℝ (Fin N), ∑ r : Fin k, ⟪e r, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
    intro v
    let proj := ∑ r : Fin k, ⟪e r, v⟫ • e r
    have hnn : 0 ≤ ‖v - proj‖ ^ 2 := sq_nonneg _
    have hproj_norm : ⟪proj, proj⟫ = ∑ r : Fin k, ⟪e r, v⟫ ^ 2 := by
      dsimp [proj]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [inner_smul_left, inner_sum]
      simp only [inner_smul_right, he_ortho]
      simp [sq]
    have hv_proj : ⟪v, proj⟫ = ∑ r : Fin k, ⟪e r, v⟫ ^ 2 := by
      dsimp [proj]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [inner_smul_right, real_inner_comm v (e r)]
      ring
    have hexp : ‖v - proj‖ ^ 2 = ‖v‖ ^ 2 - ∑ r : Fin k, ⟪e r, v⟫ ^ 2 := by
      have hvp : ⟪proj, v⟫ = ∑ r : Fin k, ⟪e r, v⟫ ^ 2 := by rw [real_inner_comm, hv_proj]
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, hvp, hv_proj, hproj_norm]
      ring
    linarith
  let A (i : Fin N) (p q : Fin n) : ℝ := u i p * u i q - (if p = q then 1 / (n : ℝ) else 0)
  let w (p q : Fin n) : EuclideanSpace ℝ (Fin N) :=
    (WithLp.equiv 2 (Fin N → ℝ)).symm fun i => A i p q
  have hsum_bessel :
      ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin k, ⟪e r, w p q⟫ ^ 2 ≤
        ∑ p : Fin n, ∑ q : Fin n, ‖w p q‖ ^ 2 :=
    Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hbessel (w p q)
  have hrhs : ∑ p : Fin n, ∑ q : Fin n, ‖w p q‖ ^ 2 = (N : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) := by
    have hw_sq : ∀ p q : Fin n, ‖w p q‖ ^ 2 = ∑ i : Fin N, A i p q ^ 2 := by
      intro p q
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, w]
      refine Finset.sum_congr rfl fun i _ => ?_
      change A i p q * A i p q = A i p q ^ 2
      ring
    simp_rw [hw_sq]
    -- Swap (p, q) with i
    have hswap : ∑ p : Fin n, ∑ q : Fin n, ∑ i : Fin N, A i p q ^ 2 =
        ∑ i : Fin N, ∑ p : Fin n, ∑ q : Fin n, A i p q ^ 2 := by
      have hq : ∀ p : Fin n, ∑ q : Fin n, ∑ i : Fin N, A i p q ^ 2 =
          ∑ i : Fin N, ∑ q : Fin n, A i p q ^ 2 := fun p => Finset.sum_comm
      simp_rw [hq]
      exact Finset.sum_comm
    rw [hswap]
    have hi_term : ∀ i : Fin N, ∑ p : Fin n, ∑ q : Fin n, A i p q ^ 2 = ((n : ℝ) - 1) / (n : ℝ) := by
      intro i
      have hui : ∑ p : Fin n, u i p ^ 2 = 1 := by
        have hsq : ‖u i‖ ^ 2 = 1 := by rw [hnorm i]; norm_num
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at hsq
        simpa [dotProduct, sq] using hsq
      have hexp : ∀ p q : Fin n, A i p q ^ 2 =
          u i p ^ 2 * u i q ^ 2 - (if p = q then (2 / (n : ℝ)) * u i p ^ 2 else 0) +
            (if p = q then (1 / (n : ℝ)) ^ 2 else 0) := by
        intro p q
        dsimp [A]
        split_ifs with h
        · subst h; ring
        · ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have s1 : ∑ p : Fin n, ∑ q : Fin n, u i p ^ 2 * u i q ^ 2 = 1 := by
        simp_rw [← Finset.mul_sum, hui, mul_one, hui]
      have s2 : ∑ p : Fin n, ∑ q : Fin n, (if p = q then (2 / (n : ℝ)) * u i p ^ 2 else 0) =
          2 / (n : ℝ) := by
        have hp : ∀ p : Fin n, ∑ q : Fin n, (if p = q then (2 / (n : ℝ)) * u i p ^ 2 else 0) =
            (2 / (n : ℝ)) * u i p ^ 2 := by
          intro p
          have h1 : ∀ q : Fin n, (if p = q then (2 / (n : ℝ)) * u i p ^ 2 else 0) =
              if q = p then (2 / (n : ℝ)) * u i p ^ 2 else 0 := fun q => by simp [eq_comm]
          simp_rw [h1, Finset.sum_ite_eq']
          simp
        simp_rw [hp, ← Finset.mul_sum, hui, mul_one]
      have s3 : ∑ p : Fin n, ∑ q : Fin n, (if p = q then (1 / (n : ℝ)) ^ 2 else 0) =
          1 / (n : ℝ) := by
        have hp : ∀ p : Fin n, ∑ q : Fin n, (if p = q then (1 / (n : ℝ)) ^ 2 else 0) =
            (1 / (n : ℝ)) ^ 2 := by
          intro p
          have h1 : ∀ q : Fin n, (if p = q then (1 / (n : ℝ)) ^ 2 else 0) =
              if q = p then (1 / (n : ℝ)) ^ 2 else 0 := fun q => by simp [eq_comm]
          simp_rw [h1, Finset.sum_ite_eq']
          simp
        simp_rw [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
      rw [s1, s2, s3]
      field_simp [hn_pos.ne']
      ring
    simp_rw [hi_term, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlhs : ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin k, ⟪e r, w p q⟫ ^ 2 =
      (k : ℝ) * ((1 - α) * (1 - β)) := by
    have hswap : ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin k, ⟪e r, w p q⟫ ^ 2 =
        ∑ r : Fin k, ∑ p : Fin n, ∑ q : Fin n, ⟪e r, w p q⟫ ^ 2 := by
      have hq : ∀ p : Fin n, ∑ q : Fin n, ∑ r : Fin k, ⟪e r, w p q⟫ ^ 2 =
          ∑ r : Fin k, ∑ q : Fin n, ⟪e r, w p q⟫ ^ 2 := fun p => Finset.sum_comm
      simp_rw [hq]
      exact Finset.sum_comm
    rw [hswap]
    have hr_term : ∀ r : Fin k, ∑ p : Fin n, ∑ q : Fin n, ⟪e r, w p q⟫ ^ 2 =
        (1 - α) * (1 - β) := by
      intro r
      have hip_r : ∀ p q : Fin n, ⟪e r, w p q⟫ = ∑ i : Fin N, e r i * (u i p * u i q) := by
        intro p q
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, w]
        have hterm : ∀ i : Fin N, A i p q * e r i =
            e r i * (u i p * u i q) - (if p = q then 1 / (n : ℝ) else 0) * e r i := by
          intro i; dsimp [A]; ring
        change ∑ i : Fin N, A i p q * e r i = _
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, he_sum r, mul_zero, sub_zero]
      simp_rw [hip_r]
      have hsq : ∀ p q : Fin n, (∑ i : Fin N, e r i * (u i p * u i q)) ^ 2 =
          ∑ i : Fin N, ∑ j : Fin N, (e r i * e r j) * ((u i p * u j p) * (u i q * u j q)) := by
        intro p q
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hsq]
      have hswap_ij : ∑ p : Fin n, ∑ q : Fin n, ∑ i : Fin N, ∑ j : Fin N,
            (e r i * e r j) * ((u i p * u j p) * (u i q * u j q)) =
          ∑ i : Fin N, ∑ j : Fin N, (e r i * e r j) *
            ((∑ p : Fin n, u i p * u j p) * (∑ q : Fin n, u i q * u j q)) := by
        have hq : ∀ p : Fin n, ∑ q : Fin n, ∑ i : Fin N, ∑ j : Fin N,
              (e r i * e r j) * ((u i p * u j p) * (u i q * u j q)) =
            ∑ i : Fin N, ∑ j : Fin N, ∑ q : Fin n,
              (e r i * e r j) * ((u i p * u j p) * (u i q * u j q)) := by
          intro p
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        simp_rw [hq]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [hswap_ij]
      have hu_ip : ∀ i j : Fin N, ∑ p : Fin n, u i p * u j p = ⟪u i, u j⟫ := by
        intro i j
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mul_comm]
      simp_rw [hu_ip]
      have hquad : ∀ i j : Fin N, ⟪u i, u j⟫ * ⟪u i, u j⟫ =
          (if i = j then (1 - α) * (1 - β) else 0) + (α + β) * ⟪u i, u j⟫ - α * β := by
        intro i j
        by_cases hij : i = j
        · subst hij
          have hii : ⟪u i, u i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm i]; norm_num
          rw [hii]; simp; ring
        · simp only [hij, ↓reduceIte]
          rcases hip i j hij with h | h <;> rw [h] <;> ring
      have hdecomp : ∀ i j : Fin N,
          (e r i * e r j) * (⟪u i, u j⟫ * ⟪u i, u j⟫) =
            (if i = j then (1 - α) * (1 - β) * (e r i * e r i) else 0) +
            (α + β) * ⟪e r i • u i, e r j • u j⟫ -
            (α * β) * (e r i * e r j) := by
        intro i j
        rw [hquad i j, inner_smul_left, inner_smul_right]
        simp only [starRingEnd_apply, star_trivial]
        by_cases hij : i = j
        · subst hij; simp; ring
        · simp [hij]; ring
      simp_rw [hdecomp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have s_diag : ∑ i : Fin N, ∑ j : Fin N,
            (if i = j then (1 - α) * (1 - β) * (e r i * e r i) else 0) =
          (1 - α) * (1 - β) := by
        have hi : ∀ i : Fin N, ∑ j : Fin N,
            (if i = j then (1 - α) * (1 - β) * (e r i * e r i) else 0) =
            (1 - α) * (1 - β) * (e r i * e r i) := by
          intro i
          have h1 : ∀ j : Fin N, (if i = j then (1 - α) * (1 - β) * (e r i * e r i) else 0) =
              if j = i then (1 - α) * (1 - β) * (e r i * e r i) else 0 := fun j => by simp [eq_comm]
          simp_rw [h1, Finset.sum_ite_eq']
          simp
        simp_rw [hi, ← Finset.mul_sum]
        have he_sq : ∑ i : Fin N, e r i * e r i = 1 := by
          have h1 := he_ortho r r
          simp only [↓reduceIte] at h1
          rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
          simpa [dotProduct] using h1
        rw [he_sq, mul_one]
      have s_vec : ∑ i : Fin N, ∑ j : Fin N, (α + β) * ⟪e r i • u i, e r j • u j⟫ = 0 := by
        have h1 : ∑ i : Fin N, ∑ j : Fin N, (α + β) * ⟪e r i • u i, e r j • u j⟫ =
            (α + β) * ⟪∑ i : Fin N, e r i • u i, ∑ j : Fin N, e r j • u j⟫ := by
          simp_rw [← Finset.mul_sum, sum_inner, inner_sum]
        rw [h1, he_vec r, inner_zero_left, mul_zero]
      have s_const : ∑ i : Fin N, ∑ j : Fin N, (α * β) * (e r i * e r j) = 0 := by
        have h1 : ∑ i : Fin N, ∑ j : Fin N, (α * β) * (e r i * e r j) =
            (α * β) * ((∑ i : Fin N, e r i) * (∑ j : Fin N, e r j)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [h1, he_sum r, zero_mul, mul_zero]
      rw [s_diag, s_vec, s_const, add_zero, sub_zero]
    simp_rw [hr_term, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmain : (k : ℝ) * ((1 - α) * (1 - β)) ≤ (N : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) := by
    linarith [hsum_bessel, hlhs, hrhs]
  have hcomb : ((N : ℝ) - ((n : ℝ) + 1)) * ((1 - α) * (1 - β)) ≤ (k : ℝ) * ((1 - α) * (1 - β)) :=
    mul_le_mul_of_nonneg_right hrank h0
  linarith

/-- Glazyrin–Yu (2018) second-derived bound for `a = 1 / 3` (`d ≥ 4`):
`N_{1/3}(d) ≤ 2 + 32 * (d - 1) * (d - 2) / (7 * d + 11) + 2 * (d - 2)`. -/
theorem glazyrin_yu_a13_second_derived {d m : ℕ} (hd : 4 ≤ d)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (hx : IsEquiangularWith (1 / 3) x) :
    (m : ℝ) ≤ 2 + 32 * ((d : ℝ) - 1) * ((d : ℝ) - 2) / (7 * (d : ℝ) + 11) + 2 * ((d : ℝ) - 2) := by
  have hd_real : (4 : ℝ) ≤ d := Nat.cast_le.mpr hd
  have hdenom : 0 < 7 * (d : ℝ) + 11 := by linarith
  have hd2_nonneg : 0 ≤ (d : ℝ) - 2 := by linarith
  have hd1_nonneg : 0 ≤ (d : ℝ) - 1 := by linarith
  by_cases hm2 : m ≤ 2
  · have hm_real : (m : ℝ) ≤ 2 := by exact_mod_cast hm2
    have hterm : 0 ≤ 32 * ((d : ℝ) - 1) * ((d : ℝ) - 2) / (7 * (d : ℝ) + 11) := by positivity
    linarith
  have hm3 : 3 ≤ m := by omega
  let p := x ⟨0, by omega⟩
  let y (i : Fin (m - 1)) : EuclideanSpace ℝ (Fin d) :=
    (if 0 ≤ ⟪x ⟨i.1 + 1, by omega⟩, p⟫ then (1 : ℝ) else -1) • x ⟨i.1 + 1, by omega⟩
  have hy_norm : ∀ i, ‖y i‖ = 1 := by
    intro i; dsimp [y]; rw [norm_smul, hx.1 ⟨i.1 + 1, by omega⟩, mul_one]
    split_ifs <;> norm_num
  have hy_p : ∀ i, ⟪y i, p⟫ = 1 / 3 := by
    intro i
    have hne : (⟨i.1 + 1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have habs := hx.2 ⟨i.1 + 1, by omega⟩ ⟨0, by omega⟩ hne
    dsimp [y]; rw [inner_smul_left]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 3) |>.mp habs with h | h
    · have hle : 0 ≤ ⟪x ⟨i.1 + 1, by omega⟩, p⟫ := by linarith
      simp [hle]; linarith
    · have hlt : ¬ (0 ≤ ⟪x ⟨i.1 + 1, by omega⟩, p⟫) := by linarith
      simp [hlt]; linarith
  rcases derived_spherical_set (by omega : 2 ≤ d) (by norm_num : (1 / 3 : ℝ) ^ 2 < 1)
      p (hx.1 ⟨0, by omega⟩) y hy_norm hy_p with ⟨n1, u, hn1_eq, hu_norm, hu_ip⟩
  have hn1_ge : 3 ≤ n1 := by omega
  have hu_two : ∀ i j : Fin (m - 1), i ≠ j → ⟪u i, u j⟫ = 1 / 4 ∨ ⟪u i, u j⟫ = -(1 / 2) := by
    intro i j hij
    rw [hu_ip i j]
    have hne : (⟨i.1 + 1, by omega⟩ : Fin m) ≠ ⟨j.1 + 1, by omega⟩ := by
      intro h; apply hij; ext; have := congrArg Fin.val h; dsimp at this; omega
    have habs : |⟪y i, y j⟫| = 1 / 3 := by
      dsimp [y]
      rw [inner_smul_left, inner_smul_right, abs_mul, abs_mul]
      simp only [starRingEnd_apply, star_trivial]
      have hs : ∀ b : Prop, ∀ [Decidable b], |if b then (1 : ℝ) else -1| = 1 := by
        intro b _; split_ifs <;> norm_num
      rw [hs, hs, one_mul, one_mul]
      exact hx.2 _ _ hne
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 3) |>.mp habs with h | h
    · left; rw [h]; norm_num
    · right; rw [h]; norm_num
  -- Split remaining `m - 2` points by inner product with `u 0`
  have hm1_pos : 0 < m - 1 := by omega
  let u0 := u ⟨0, hm1_pos⟩
  let I1 := Finset.univ.filter fun i : Fin (m - 2) => ⟪u ⟨i.1 + 1, by omega⟩, u0⟫ = 1 / 4
  let I2 := Finset.univ.filter fun i : Fin (m - 2) => ⟪u ⟨i.1 + 1, by omega⟩, u0⟫ = -(1 / 2)
  have hpart : I1.card + I2.card = m - 2 := by
    have hdisj : Disjoint I1 I2 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_filter] at hi1 hi2
      linarith
    have hunion : I1 ∪ I2 = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, I1, I2]
      exact hu_two ⟨i.1 + 1, by omega⟩ ⟨0, hm1_pos⟩ (by
        intro h; have := congrArg Fin.val h; simp at this)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  -- Bound `I1`
  have hI1 : (I1.card : ℝ) ≤ 32 * ((d : ℝ) - 1) * ((d : ℝ) - 2) / (7 * (d : ℝ) + 11) := by
    let e1 := I1.equivFin
    let y1 (t : Fin I1.card) : EuclideanSpace ℝ (Fin n1) := u ⟨(e1.symm t).1.1 + 1, by omega⟩
    have hy1_norm : ∀ t, ‖y1 t‖ = 1 := fun t => hu_norm _
    have hy1_p : ∀ t, ⟪y1 t, u0⟫ = 1 / 4 := by
      intro t
      have hmem := (e1.symm t).2
      rw [Finset.mem_filter] at hmem
      exact hmem.2
    rcases derived_spherical_set (by omega : 2 ≤ n1) (by norm_num : (1 / 4 : ℝ) ^ 2 < 1)
        u0 (hu_norm ⟨0, hm1_pos⟩) y1 hy1_norm hy1_p with ⟨n2, v1, hn2_eq, hv1_norm, hv1_ip⟩
    have hn2_eq_d : n2 = d - 2 := by omega
    have hn2_ge : 1 ≤ n2 := by omega
    have hv1_two : ∀ s t : Fin I1.card, s ≠ t →
        ⟪v1 s, v1 t⟫ = 1 / 5 ∨ ⟪v1 s, v1 t⟫ = -(3 / 5) := by
      intro s t hst
      rw [hv1_ip s t]
      have hne : (⟨(e1.symm s).1.1 + 1, by omega⟩ : Fin (m - 1)) ≠
          ⟨(e1.symm t).1.1 + 1, by omega⟩ := by
        intro h; apply hst; apply e1.symm.injective; apply Subtype.ext; apply Fin.ext
        have := congrArg Fin.val h; dsimp at this; omega
      rcases hu_two _ _ hne with h | h <;> rw [h]
      · left; norm_num
      · right; norm_num
    have hP2 := two_distance_P2_bound hn2_ge (by norm_num : (0 : ℝ) ≤ (1 - 1 / 5) * (1 - -(3 / 5)))
      v1 hv1_norm hv1_two
    have hn2_cast : (n2 : ℝ) = (d : ℝ) - 2 := by
      rw [hn2_eq_d, Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; ring
    rw [hn2_cast] at hP2
    have hcoef : (1 - 1 / 5) * (1 - -(3 / 5)) - (((d : ℝ) - 2) - 1) / ((d : ℝ) - 2) =
        (7 * (d : ℝ) + 11) / (25 * ((d : ℝ) - 2)) := by
      have hd2_ne : (d : ℝ) - 2 ≠ 0 := by linarith
      field_simp [hd2_ne]; ring
    have hrhs_eq : ((d : ℝ) - 2 + 1) * ((1 - 1 / 5) * (1 - -(3 / 5))) =
        32 * ((d : ℝ) - 1) / 25 := by ring
    rw [hcoef, hrhs_eq] at hP2
    have h25 : (0 : ℝ) < 25 * ((d : ℝ) - 2) := by linarith
    rw [le_div_iff₀ hdenom]
    have hmul := (mul_le_mul_iff_of_pos_right h25).mpr hP2
    have hl : (I1.card : ℝ) * ((7 * (d : ℝ) + 11) / (25 * ((d : ℝ) - 2))) * (25 * ((d : ℝ) - 2)) =
        (I1.card : ℝ) * (7 * (d : ℝ) + 11) := by
      have hd2_ne : (d : ℝ) - 2 ≠ 0 := by linarith
      field_simp [hd2_ne]
    have hr : 32 * ((d : ℝ) - 1) / 25 * (25 * ((d : ℝ) - 2)) =
        32 * ((d : ℝ) - 1) * ((d : ℝ) - 2) := by ring
    linarith
  -- Bound `I2`
  have hI2 : (I2.card : ℝ) ≤ 2 * ((d : ℝ) - 2) := by
    let e2 := I2.equivFin
    let y2 (t : Fin I2.card) : EuclideanSpace ℝ (Fin n1) := u ⟨(e2.symm t).1.1 + 1, by omega⟩
    have hy2_norm : ∀ t, ‖y2 t‖ = 1 := fun t => hu_norm _
    have hy2_p : ∀ t, ⟪y2 t, u0⟫ = -(1 / 2) := by
      intro t
      have hmem := (e2.symm t).2
      rw [Finset.mem_filter] at hmem
      exact hmem.2
    rcases derived_spherical_set (by omega : 2 ≤ n1) (by norm_num : (-(1 / 2 : ℝ)) ^ 2 < 1)
        u0 (hu_norm ⟨0, hm1_pos⟩) y2 hy2_norm hy2_p with ⟨n2, v2, hn2_eq, hv2_norm, hv2_ip⟩
    have hn2_eq_d : n2 = d - 2 := by omega
    have hn2_ge : 1 ≤ n2 := by omega
    have hv2_two : ∀ s t : Fin I2.card, s ≠ t →
        ⟪v2 s, v2 t⟫ = 0 ∨ ⟪v2 s, v2 t⟫ = -1 := by
      intro s t hst
      rw [hv2_ip s t]
      have hne : (⟨(e2.symm s).1.1 + 1, by omega⟩ : Fin (m - 1)) ≠
          ⟨(e2.symm t).1.1 + 1, by omega⟩ := by
        intro h; apply hst; apply e2.symm.injective; apply Subtype.ext; apply Fin.ext
        have := congrArg Fin.val h; dsimp at this; omega
      rcases hu_two _ _ hne with h | h <;> rw [h]
      · left; norm_num
      · right; norm_num
    have hP2 := two_distance_P2_bound hn2_ge (by norm_num : (0 : ℝ) ≤ (1 - 0) * (1 - -1))
      v2 hv2_norm hv2_two
    have hn2_cast : (n2 : ℝ) = (d : ℝ) - 2 := by
      rw [hn2_eq_d, Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; ring
    rw [hn2_cast] at hP2
    have hcoef : (1 - 0) * (1 - -1) - (((d : ℝ) - 2) - 1) / ((d : ℝ) - 2) =
        ((d : ℝ) - 1) / ((d : ℝ) - 2) := by
      have hd2_ne : (d : ℝ) - 2 ≠ 0 := by linarith
      field_simp [hd2_ne]; ring
    have hrhs_eq : ((d : ℝ) - 2 + 1) * ((1 - 0) * (1 - -1)) = 2 * ((d : ℝ) - 1) := by ring
    rw [hcoef, hrhs_eq] at hP2
    have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hmul := (mul_le_mul_iff_of_pos_right hd2_pos).mpr hP2
    have hl : (I2.card : ℝ) * (((d : ℝ) - 1) / ((d : ℝ) - 2)) * ((d : ℝ) - 2) =
        (I2.card : ℝ) * ((d : ℝ) - 1) := by
      field_simp [hd2_pos.ne']
    rw [hl] at hmul
    nlinarith
  have hm_eq : (m : ℝ) = 2 + (I1.card : ℝ) + (I2.card : ℝ) := by
    have : m = 2 + I1.card + I2.card := by omega
    exact_mod_cast this
  linarith

end LeapsInBounds.Proofs.EquiangularLines
