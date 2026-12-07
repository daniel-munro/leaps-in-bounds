module

public import LeapsInBounds.Proofs.EquiangularLines.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Gerzon's Absolute Bound and the van Lint–Seidel Relative Bound

- `gerzon_bound`: For all `d ≥ 1`, `UpperBound d (d * (d + 1) / 2)` via linear independence
  of the upper-triangular rank-1 symmetric tensors `i ↦ (fun (p : {p : Fin d × Fin d // p.1 ≤ p.2}) => x i p.1 * x i p.2)`.
- `relative_bound_ineq`: If `0 ≤ a`, `a < 1`, and `IsEquiangularWith a x`, then
  `(m : ℝ) * (1 - d * a^2) ≤ d * (1 - a^2)`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.EquiangularLines

open RealInnerProductSpace BigOperators

/-- Elementary Cauchy–Schwarz over `Finset.univ : Finset (Fin n)`: `(∑ i, f i)^2 ≤ n * ∑ i, (f i)^2`. -/
lemma sq_sum_le_fin_mul_sum_sq {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 =
      2 * ((n : ℝ) * ∑ i : Fin n, f i ^ 2 - (∑ i : Fin n, f i) ^ 2) := by
    have hstep : ∀ i j : Fin n, (f i - f j) ^ 2 = f i ^ 2 - 2 * (f i * f j) + f j ^ 2 := by
      intro i j; ring
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  linarith

/-- Number of upper-triangular pairs `{(a, b) : Fin d × Fin d | a ≤ b}` equals `d * (d + 1) / 2`. -/
lemma card_upper_tri (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} = d * (d + 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hbij : Fintype.card {p : Fin (d + 1) × Fin (d + 1) // p.1 ≤ p.2} =
        Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} + (d + 1) := by
      have heq : Fintype.card {p : Fin (d + 1) × Fin (d + 1) // p.1 ≤ p.2} =
          Fintype.card ({p : Fin d × Fin d // p.1 ≤ p.2} ⊕ Fin (d + 1)) := by
        refine Fintype.card_congr ?_
        refine
          { toFun := fun ⟨⟨a, b⟩, hab⟩ =>
              if hb : b.val < d then
                Sum.inl ⟨⟨⟨a.val, lt_of_le_of_lt hab hb⟩, ⟨b.val, hb⟩⟩, hab⟩
              else
                Sum.inr a
            invFun := fun s =>
              match s with
              | Sum.inl ⟨⟨a, b⟩, hab⟩ => ⟨⟨a.castSucc, b.castSucc⟩, hab⟩
              | Sum.inr a => ⟨⟨a, Fin.last d⟩, Fin.le_last a⟩
            left_inv := by
              rintro ⟨⟨a, b⟩, hab⟩
              by_cases hb : b.val < d
              · simp [hb]
              · have hbd : b = Fin.last d := by
                  ext; exact le_antisymm (Nat.le_of_lt_succ b.isLt) (not_lt.mp hb)
                subst hbd
                simp
            right_inv := by
              rintro (⟨⟨a, b⟩, hab⟩ | a)
              · simp [b.isLt]
              · simp }
      rw [heq, Fintype.card_sum, Fintype.card_fin]
    rw [hbij, ih]
    have hmul : (d + 1) * (d + 1 + 1) = d * (d + 1) + 2 * (d + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

/-- Gram Frobenius lower bound: `m^2 ≤ d * ∑ i, ∑ j, ⟪x i, x j⟫^2` for unit vectors in `ℝ^d`. -/
theorem sum_sq_inner_ge {d m : ℕ} (_hd : 0 < d) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (hnorm : ∀ i, ‖x i‖ = 1) :
    (m : ℝ) ^ 2 ≤ (d : ℝ) * ∑ i : Fin m, ∑ j : Fin m, ⟪x i, x j⟫ ^ 2 := by
  have htr : ∑ a : Fin d, ∑ i : Fin m, (x i a) ^ 2 = (m : ℝ) := by
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin m, ∑ a : Fin d, (x i a) ^ 2 = 1 := by
      intro i
      have hi2 : ‖x i‖ ^ 2 = 1 := by rw [hnorm i]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hi2
      simpa [Real.norm_eq_abs, sq_abs] using hi2
    simp [h1]
  have hcs : (∑ a : Fin d, ∑ i : Fin m, (x i a) ^ 2) ^ 2 ≤
      (d : ℝ) * ∑ a : Fin d, (∑ i : Fin m, (x i a) ^ 2) ^ 2 :=
    sq_sum_le_fin_mul_sum_sq (fun a => ∑ i : Fin m, (x i a) ^ 2)
  have hdiag_le : ∑ a : Fin d, (∑ i : Fin m, (x i a) ^ 2) ^ 2 ≤
      ∑ a : Fin d, ∑ b : Fin d, (∑ i : Fin m, x i a * x i b) ^ 2 := by
    refine Finset.sum_le_sum fun a _ => ?_
    have := Finset.single_le_sum (s := (Finset.univ : Finset (Fin d)))
      (f := fun b => (∑ i : Fin m, x i a * x i b) ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ a)
    simpa [sq] using this
  have hfro : ∑ a : Fin d, ∑ b : Fin d, (∑ i : Fin m, x i a * x i b) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, ⟪x i, x j⟫ ^ 2 := by
    have hexp : ∀ a b : Fin d,
        (∑ i : Fin m, x i a * x i b) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m, (x i a * x i b) * (x j a * x j b) := by
      intro a b; rw [sq, Finset.sum_mul_sum]
    simp_rw [hexp]
    have hswap : ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin m, ∑ j : Fin m,
          (x i a * x i b) * (x j a * x j b) =
        ∑ i : Fin m, ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d,
          (x i a * x i b) * (x j a * x j b) := by
      calc
        ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin m, ∑ j : Fin m, (x i a * x i b) * (x j a * x j b)
            = ∑ a : Fin d, ∑ i : Fin m, ∑ b : Fin d, ∑ j : Fin m, (x i a * x i b) * (x j a * x j b) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ i : Fin m, ∑ a : Fin d, ∑ b : Fin d, ∑ j : Fin m, (x i a * x i b) * (x j a * x j b) :=
              Finset.sum_comm
        _ = ∑ i : Fin m, ∑ a : Fin d, ∑ j : Fin m, ∑ b : Fin d, (x i a * x i b) * (x j a * x j b) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ i : Fin m, ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d, (x i a * x i b) * (x j a * x j b) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hip : ⟪x i, x j⟫ = ∑ a : Fin d, x j a * x i a := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    rw [hip, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [htr] at hcs
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdmul : (d : ℝ) * ∑ a : Fin d, (∑ i : Fin m, (x i a) ^ 2) ^ 2 ≤
      (d : ℝ) * ∑ a : Fin d, ∑ b : Fin d, (∑ i : Fin m, x i a * x i b) ^ 2 :=
    mul_le_mul_of_nonneg_left hdiag_le hd_nn
  exact hcs.trans (hdmul.trans_eq (congr_arg ((d : ℝ) * ·) hfro))

/-- Exact sum of squared inner products for `IsEquiangularWith a x`. -/
lemma sum_sq_inner_eq {d m : ℕ} {a : ℝ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (hx : IsEquiangularWith a x) :
    ∑ i : Fin m, ∑ j : Fin m, ⟪x i, x j⟫ ^ 2 = (m : ℝ) + (m : ℝ) * ((m : ℝ) - 1) * a ^ 2 := by
  have hdiag : ∀ i : Fin m, ⟪x i, x i⟫ ^ 2 = 1 := by
    intro i
    rw [real_inner_self_eq_norm_sq, hx.1 i]
    norm_num
  have hoff : ∀ i j : Fin m, i ≠ j → ⟪x i, x j⟫ ^ 2 = a ^ 2 := by
    intro i j hij
    rw [← sq_abs ⟪x i, x j⟫, hx.2 i j hij]
  have hsplit : ∀ i : Fin m,
      ∑ j : Fin m, ⟪x i, x j⟫ ^ 2 = 1 + ((m : ℝ) - 1) * a ^ 2 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i]
    have hsub : ∑ j ∈ Finset.univ.erase i, ⟪x i, x j⟫ ^ 2 =
        ∑ _j ∈ Finset.univ.erase i, a ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      exact hoff i j (Finset.ne_of_mem_erase hj).symm
    rw [hsub, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm1 : 1 ≤ m := Fin.pos i
    rw [Nat.cast_sub hm1, Nat.cast_one]
  simp_rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- van Lint–Seidel relative bound inequality. -/
theorem relative_bound_ineq {d m : ℕ} (hd : 0 < d) {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (hx : IsEquiangularWith a x) :
    (m : ℝ) * (1 - (d : ℝ) * a ^ 2) ≤ (d : ℝ) * (1 - a ^ 2) := by
  by_cases hm : m ≤ 1
  · have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
    have ha1 : a ^ 2 ≤ 1 := by nlinarith
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · simp; nlinarith
    · simp; nlinarith
  · have hge := sum_sq_inner_ge hd x hx.1
    rw [sum_sq_inner_eq x hx] at hge
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    nlinarith

/-- Gerzon's absolute bound: `N(d) ≤ d * (d + 1) / 2` for all `d ≥ 1`. -/
theorem gerzon_bound {d : ℕ} (hd : 0 < d) : UpperBound d (d * (d + 1) / 2) := by
  intro m x hx
  rcases isEquiangular_to_with hx with ⟨a, ha, hxw⟩
  by_cases hm1 : m ≤ 1
  · have hd1 : 1 ≤ d * (d + 1) / 2 := by
      have : 2 ≤ d * (d + 1) := by nlinarith
      omega
    omega
  · have hm2 : 2 ≤ m := by omega
    have ha0 : 0 ≤ a := isEquiangularWith_nonneg hxw hm2
    let U := {p : Fin d × Fin d // p.1 ≤ p.2}
    let Φ : Fin m → (U → ℝ) := fun i p => x i p.1.1 * x i p.1.2
    have hli : LinearIndependent ℝ Φ := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hfull : ∀ p q : Fin d, ∑ i : Fin m, c i * (x i p * x i q) = 0 := by
        intro p q
        by_cases hpq : p ≤ q
        · have := congr_fun hc ⟨(p, q), hpq⟩
          simpa [Φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] using this
        · have hqp : q ≤ p := le_of_not_ge hpq
          have := congr_fun hc ⟨(q, p), hqp⟩
          simp only [Φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
          simpa [mul_comm (x _ p) (x _ q), mul_assoc] using this
      have hgram : ∀ j : Fin m, ∑ i : Fin m, c i * ⟪x i, x j⟫ ^ 2 = 0 := by
        intro j
        have hsum : ∑ p : Fin d, ∑ q : Fin d,
            (∑ i : Fin m, c i * (x i p * x i q)) * (x j p * x j q) = 0 := by
          simp [hfull]
        have heq : ∑ p : Fin d, ∑ q : Fin d,
            (∑ i : Fin m, c i * (x i p * x i q)) * (x j p * x j q) =
            ∑ i : Fin m, c i * ⟪x i, x j⟫ ^ 2 := by
          have h1 : ∀ p q : Fin d,
              (∑ i : Fin m, c i * (x i p * x i q)) * (x j p * x j q) =
              ∑ i : Fin m, c i * (x i p * x i q) * (x j p * x j q) := fun p q => Finset.sum_mul _ _ _
          simp_rw [h1]
          have hswap : ∑ p : Fin d, ∑ q : Fin d, ∑ i : Fin m, c i * (x i p * x i q) * (x j p * x j q) =
              ∑ i : Fin m, ∑ p : Fin d, ∑ q : Fin d, c i * (x i p * x i q) * (x j p * x j q) := by
            calc
              ∑ p : Fin d, ∑ q : Fin d, ∑ i : Fin m, c i * (x i p * x i q) * (x j p * x j q)
                  = ∑ p : Fin d, ∑ i : Fin m, ∑ q : Fin d, c i * (x i p * x i q) * (x j p * x j q) := by
                    refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
              _ = ∑ i : Fin m, ∑ p : Fin d, ∑ q : Fin d, c i * (x i p * x i q) * (x j p * x j q) :=
                    Finset.sum_comm
          rw [hswap]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hip : ⟪x i, x j⟫ = ∑ p : Fin d, x j p * x i p := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct]
          rw [hip, sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          ring
        linarith
      have hquad : ∑ j : Fin m, c j * (∑ i : Fin m, c i * ⟪x i, x j⟫ ^ 2) = 0 := by
        simp [hgram]
      have hquad_eq : ∑ j : Fin m, c j * (∑ i : Fin m, c i * ⟪x i, x j⟫ ^ 2) =
          (1 - a ^ 2) * ∑ i : Fin m, c i ^ 2 + a ^ 2 * (∑ i : Fin m, c i) ^ 2 := by
        have hsq : ∀ i j : Fin m, ⟪x i, x j⟫ ^ 2 = if i = j then 1 else a ^ 2 := by
          intro i j
          by_cases hij : i = j
          · subst hij; simp [hxw.1 i]
          · simp [hij, ← sq_abs ⟪x i, x j⟫, hxw.2 i j hij]
        simp_rw [hsq]
        have hstep : ∀ j : Fin m,
            ∑ i : Fin m, c i * (if i = j then (1 : ℝ) else a ^ 2) =
              (1 - a ^ 2) * c j + a ^ 2 * ∑ i : Fin m, c i := by
          intro j
          have : ∑ i : Fin m, c i * (if i = j then (1 : ℝ) else a ^ 2) =
              ∑ i : Fin m, ((if i = j then (1 - a ^ 2) * c i else 0) + a ^ 2 * c i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> ring
          rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp [← Finset.mul_sum]
        simp_rw [hstep, mul_add, Finset.sum_add_distrib]
        have hs1 : ∑ j : Fin m, c j * ((1 - a ^ 2) * c j) = (1 - a ^ 2) * ∑ j : Fin m, c j ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hs2 : ∑ j : Fin m, c j * (a ^ 2 * ∑ i : Fin m, c i) = a ^ 2 * (∑ i : Fin m, c i) ^ 2 := by
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul, ← Finset.sum_mul, sq]
          ring
        rw [hs1, hs2]
      have h1a : 0 < 1 - a ^ 2 := by nlinarith
      have hsum_sq_zero : ∑ i : Fin m, c i ^ 2 = 0 := by
        have hnn1 : 0 ≤ (1 - a ^ 2) * ∑ i : Fin m, c i ^ 2 :=
          mul_nonneg h1a.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
        have hnn2 : 0 ≤ a ^ 2 * (∑ i : Fin m, c i) ^ 2 :=
          mul_nonneg (sq_nonneg a) (sq_nonneg _)
        have hz : (1 - a ^ 2) * ∑ i : Fin m, c i ^ 2 = 0 := by linarith
        rcases mul_eq_zero.mp hz with h0 | h0
        · linarith
        · exact h0
      intro i
      have hi_le : c i ^ 2 ≤ ∑ j : Fin m, c j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)
      have hi0 : c i ^ 2 = 0 := le_antisymm (hsum_sq_zero ▸ hi_le) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hi0
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_pi, Fintype.card_fin] at hcard
    simpa [U, card_upper_tri d] using hcard

/-- Orthogonal lines (`a = 0`) in `ℝ^d` have cardinality at most `d`. -/
theorem orthogonal_bound {d m : ℕ} (hd : 0 < d) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (hx : IsEquiangularWith 0 x) : m ≤ d := by
  have hrel := relative_bound_ineq hd (le_refl 0) zero_lt_one x hx
  simp only [sq, mul_zero, sub_zero, mul_one] at hrel
  exact Nat.cast_le.mp hrel

/-- Monotone integer-denominator relative bound: if `1 ≤ d < q0^2`, `2 ≤ q0 ≤ q`,
and `d * (q0^2 - 1) / (q0^2 - d) ≤ ub`, then `N_{1/q}(d) ≤ ub`. -/
theorem relative_bound_mono_nat {d q0 q ub : ℕ} (hd : 1 ≤ d) (hq0 : 2 ≤ q0) (hq : q0 ≤ q)
    (hlt : d < q0 ^ 2) (hub : d * (q0 ^ 2 - 1) / (q0 ^ 2 - d) ≤ ub) :
    FixedAngleUpperBound (1 / (q : ℝ)) d ub := by
  intro m x hx
  have hq0_real : (2 : ℝ) ≤ q0 := Nat.cast_le.mpr hq0
  have hqq0_real : (q0 : ℝ) ≤ q := Nat.cast_le.mpr hq
  have hq_pos : (0 : ℝ) < q := by linarith
  have ha0 : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
  have ha1 : (1 : ℝ) / (q : ℝ) < 1 := by rw [div_lt_one hq_pos]; linarith
  have hrel := relative_bound_ineq (by omega : 0 < d) ha0 ha1 x hx
  have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  have hmul : (m : ℝ) * ((q : ℝ) ^ 2 - (d : ℝ)) ≤ (d : ℝ) * ((q : ℝ) ^ 2 - 1) := by
    have h1 : (m : ℝ) * (1 - (d : ℝ) * (1 / (q : ℝ)) ^ 2) * (q : ℝ) ^ 2 ≤
        (d : ℝ) * (1 - (1 / (q : ℝ)) ^ 2) * (q : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hrel hq2_pos.le
    have hl : (m : ℝ) * (1 - (d : ℝ) * (1 / (q : ℝ)) ^ 2) * (q : ℝ) ^ 2 =
        (m : ℝ) * ((q : ℝ) ^ 2 - (d : ℝ)) := by field_simp [hq_pos.ne']
    have hr : (d : ℝ) * (1 - (1 / (q : ℝ)) ^ 2) * (q : ℝ) ^ 2 =
        (d : ℝ) * ((q : ℝ) ^ 2 - 1) := by field_simp [hq_pos.ne']
    linarith
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq0d_pos : (0 : ℝ) < (q0 : ℝ) ^ 2 - (d : ℝ) := by
    have : (d : ℝ) < (q0 : ℝ) ^ 2 := by exact_mod_cast hlt
    linarith
  have hqd_pos : (0 : ℝ) < (q : ℝ) ^ 2 - (d : ℝ) := by
    have : (q0 : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith
    linarith
  have hmono : ((q : ℝ) ^ 2 - 1) * ((q0 : ℝ) ^ 2 - (d : ℝ)) ≤
      ((q0 : ℝ) ^ 2 - 1) * ((q : ℝ) ^ 2 - (d : ℝ)) := by
    have hdiff : ((q0 : ℝ) ^ 2 - 1) * ((q : ℝ) ^ 2 - (d : ℝ)) -
        ((q : ℝ) ^ 2 - 1) * ((q0 : ℝ) ^ 2 - (d : ℝ)) =
        ((d : ℝ) - 1) * ((q : ℝ) ^ 2 - (q0 : ℝ) ^ 2) := by ring
    have hq_sq : 0 ≤ (q : ℝ) ^ 2 - (q0 : ℝ) ^ 2 := by nlinarith
    have hd1 : 0 ≤ (d : ℝ) - 1 := by linarith
    nlinarith
  have hm_q0 : (m : ℝ) * ((q0 : ℝ) ^ 2 - (d : ℝ)) ≤ (d : ℝ) * ((q0 : ℝ) ^ 2 - 1) := by
    have h1 : (m : ℝ) * ((q : ℝ) ^ 2 - (d : ℝ)) * ((q0 : ℝ) ^ 2 - (d : ℝ)) ≤
        (d : ℝ) * ((q : ℝ) ^ 2 - 1) * ((q0 : ℝ) ^ 2 - (d : ℝ)) :=
      mul_le_mul_of_nonneg_right hmul hq0d_pos.le
    have h2 : (d : ℝ) * ((q : ℝ) ^ 2 - 1) * ((q0 : ℝ) ^ 2 - (d : ℝ)) ≤
        (d : ℝ) * ((q0 : ℝ) ^ 2 - 1) * ((q : ℝ) ^ 2 - (d : ℝ)) := by
      have : 0 ≤ (d : ℝ) := by linarith
      nlinarith
    have h3 : (m : ℝ) * ((q0 : ℝ) ^ 2 - (d : ℝ)) * ((q : ℝ) ^ 2 - (d : ℝ)) ≤
        (d : ℝ) * ((q0 : ℝ) ^ 2 - 1) * ((q : ℝ) ^ 2 - (d : ℝ)) := by linarith
    exact le_of_mul_le_mul_right h3 hqd_pos
  have hm_nat : m * (q0 ^ 2 - d) ≤ d * (q0 ^ 2 - 1) := by
    have hcast : ((m * (q0 ^ 2 - d) : ℕ) : ℝ) ≤ ((d * (q0 ^ 2 - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlt.le, Nat.cast_sub (by nlinarith : 1 ≤ q0 ^ 2)]
      push_cast; exact hm_q0
    exact Nat.cast_le.mp hcast
  have hdiv : m ≤ d * (q0 ^ 2 - 1) / (q0 ^ 2 - d) :=
    (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hlt)).mpr hm_nat
  exact le_trans hdiv hub

end LeapsInBounds.Proofs.EquiangularLines
