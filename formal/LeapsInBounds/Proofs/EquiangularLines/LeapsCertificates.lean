module

public import LeapsInBounds.Proofs.EquiangularLines.Defs
public import LeapsInBounds.Proofs.EquiangularLines.GerzonRelative
public import LeapsInBounds.Proofs.EquiangularLines.GlazyrinYu
public import LeapsInBounds.Proofs.EquiangularLines.Neumann

/-!
# Lean 4 Certificates for `Leaps in Bounds` (`d = 2..43`)

Pure-kernel `UpperBound d ub` certificates for all 32 dimensions in `d ∈ {2..11, 21..43}`
and `LowerBound d lb` certificates for `d ∈ {2..14}` matching `equiangular-lines.csv`
in `leaps-in-bounds`. Zero `sorry`, zero `native_decide`, standard axioms only.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.EquiangularLines

open RealInnerProductSpace BigOperators

/-! ## Upper Bound Dispatcher and `Leaps in Bounds` Upper Certificates -/

/-- Dispatcher: if `1 ≤ d`, `2 * d ≤ ub`, and `N_{1/q}(d) ≤ ub` for every odd `q ≥ 3`,
then `N(d) ≤ ub`. -/
theorem upperBound_via_neumann {d ub : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ ub)
    (hodd : ∀ q : ℕ, 3 ≤ q → Odd q → FixedAngleUpperBound (1 / (q : ℝ)) d ub) :
    UpperBound d ub := by
  intro m x hx
  rcases isEquiangular_to_with hx with ⟨a, ha1, hnorm, hip⟩
  let hxw : IsEquiangularWith a x := ⟨hnorm, hip⟩
  by_cases hm_le : m ≤ 2 * d
  · exact le_trans hm_le h2d
  · have ha0 : 0 ≤ a := by
      have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      have := hip ⟨0, by omega⟩ ⟨1, by omega⟩ hne
      linarith [abs_nonneg ⟪x ⟨0, by omega⟩, x ⟨1, by omega⟩⟫]
    by_cases ha_zero : a = 0
    · rw [ha_zero] at hxw
      exact le_trans (orthogonal_bound (by omega) x hxw) (by omega)
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
      rcases neumann_odd_integer ha_pos ha1 (by omega) x hxw with ⟨q, hq3, hqodd, rfl⟩
      exact hodd q hq3 hqodd m x hxw

theorem upperBound_d2 : UpperBound 2 3 := gerzon_bound (by norm_num)
theorem upperBound_d3 : UpperBound 3 6 := gerzon_bound (by norm_num)

theorem upperBound_d5 : UpperBound 5 10 :=
  upperBound_via_neumann (by norm_num) (by norm_num) fun q hq _ =>
    relative_bound_mono_nat (by norm_num) (by norm_num) hq (by norm_num) (by norm_num)

theorem upperBound_d6 : UpperBound 6 16 :=
  upperBound_via_neumann (by norm_num) (by norm_num) fun q hq _ =>
    relative_bound_mono_nat (by norm_num) (by norm_num) hq (by norm_num) (by norm_num)

theorem upperBound_d7 : UpperBound 7 28 := gerzon_bound (by norm_num)

/-- Uniform upper bound `N(d) ≤ 28` for `8 ≤ d ≤ 11`. -/
theorem upperBound_plateau_28 {d : ℕ} (hd1 : 8 ≤ d) (hd2 : d ≤ 11) : UpperBound d 28 := by
  refine upperBound_via_neumann (by omega) (by omega) fun q hq3 hqodd => ?_
  by_cases hq3_eq : q = 3
  · subst hq3_eq
    simpa using glazyrin_yu_plateau (by norm_num : 3 ≤ 3) (by omega) (by omega)
  · have hq5 : 5 ≤ q := by
      rcases hqodd with ⟨t, ht⟩
      omega
    exact relative_bound_mono_nat (by omega) (by norm_num : 2 ≤ 5) hq5 (by omega) (by
      have : d * (5 ^ 2 - 1) ≤ 28 * (5 ^ 2 - d) := by omega
      exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega))

theorem upperBound_d8 : UpperBound 8 28 := upperBound_plateau_28 (by norm_num) (by norm_num)
theorem upperBound_d9 : UpperBound 9 28 := upperBound_plateau_28 (by norm_num) (by norm_num)
theorem upperBound_d10 : UpperBound 10 28 := upperBound_plateau_28 (by norm_num) (by norm_num)
theorem upperBound_d11 : UpperBound 11 28 := upperBound_plateau_28 (by norm_num) (by norm_num)

private lemma a13_bound_nat {d ub : ℕ} (hd : 4 ≤ d)
    (hpoly : 32 * ((d : ℝ) - 1) * ((d : ℝ) - 2) ≤ ((ub : ℝ) - 2 - 2 * ((d : ℝ) - 2)) * (7 * (d : ℝ) + 11)) :
    FixedAngleUpperBound (1 / (3 : ℝ)) d ub := by
  intro m x hx
  have hgy := glazyrin_yu_a13_second_derived hd x hx
  have hd_real : (4 : ℝ) ≤ d := Nat.cast_le.mpr hd
  have hdenom : 0 < 7 * (d : ℝ) + 11 := by linarith
  have hfrac : 32 * ((d : ℝ) - 1) * ((d : ℝ) - 2) / (7 * (d : ℝ) + 11) ≤
      (ub : ℝ) - 2 - 2 * ((d : ℝ) - 2) := (div_le_iff₀ hdenom).mpr hpoly
  have hm_r : (m : ℝ) ≤ (ub : ℝ) := by
    calc (m : ℝ) ≤ 2 + 32 * ((d : ℝ) - 1) * ((d : ℝ) - 2) / (7 * (d : ℝ) + 11) + 2 * ((d : ℝ) - 2) := hgy
      _ ≤ 2 + ((ub : ℝ) - 2 - 2 * ((d : ℝ) - 2)) + 2 * ((d : ℝ) - 2) := by linarith
      _ = (ub : ℝ) := by ring
  exact Nat.cast_le.mp hm_r

theorem upperBound_d21 : UpperBound 21 126 := by
  refine upperBound_via_neumann (by norm_num) (by norm_num) fun q hq3 hqodd => ?_
  by_cases hq3_eq : q = 3
  · subst hq3_eq; exact a13_bound_nat (by norm_num) (by norm_num)
  · have hq5 : 5 ≤ q := by rcases hqodd with ⟨t, ht⟩; omega
    exact relative_bound_mono_nat (by norm_num) (by norm_num) hq5 (by norm_num) (by norm_num)

theorem upperBound_d22 : UpperBound 22 176 := by
  refine upperBound_via_neumann (by norm_num) (by norm_num) fun q hq3 hqodd => ?_
  by_cases hq3_eq : q = 3
  · subst hq3_eq; exact a13_bound_nat (by norm_num) (by norm_num)
  · have hq5 : 5 ≤ q := by rcases hqodd with ⟨t, ht⟩; omega
    exact relative_bound_mono_nat (by norm_num) (by norm_num) hq5 (by norm_num) (by norm_num)

theorem upperBound_d23 : UpperBound 23 276 := gerzon_bound (by norm_num)

/-- Uniform upper bound `N(d) ≤ 276` for `24 ≤ d ≤ 41`. -/
theorem upperBound_plateau_276 {d : ℕ} (hd1 : 24 ≤ d) (hd2 : d ≤ 41) : UpperBound d 276 := by
  refine upperBound_via_neumann (by omega) (by omega) fun q hq3 hqodd => ?_
  by_cases hq3_eq : q = 3
  · subst hq3_eq
    refine a13_bound_nat (by omega) ?_
    have hd_r : (24 : ℝ) ≤ d := Nat.cast_le.mpr hd1
    have hd_r2 : (d : ℝ) ≤ 41 := Nat.cast_le.mpr hd2
    have hq : 0 ≤ ((d : ℝ) - 24) * (41 - (d : ℝ)) := by nlinarith
    have hquad : 32 * ((d : ℝ) - 1) * ((d : ℝ) - 2) ≤
        ((276 : ℝ) - 2 - 2 * ((d : ℝ) - 2)) * (7 * (d : ℝ) + 11) := by nlinarith [hq]
    exact hquad
  · by_cases hq5_eq : q = 5
    · subst hq5_eq
      simpa using glazyrin_yu_plateau (by norm_num : 3 ≤ 5) (by omega) (by omega)
    · have hq7 : 7 ≤ q := by rcases hqodd with ⟨t, ht⟩; omega
      refine relative_bound_mono_nat (by omega) (by norm_num : 2 ≤ 7) hq7 (by omega) ?_
      have : d * (7 ^ 2 - 1) ≤ 276 * (7 ^ 2 - d) := by omega
      exact Nat.div_le_of_le_mul (by omega)

theorem upperBound_d24 : UpperBound 24 276 := upperBound_plateau_276 (by norm_num) (by norm_num)
theorem upperBound_d25 : UpperBound 25 276 := upperBound_plateau_276 (by norm_num) (by norm_num)
theorem upperBound_d26 : UpperBound 26 276 := upperBound_plateau_276 (by norm_num) (by norm_num)
theorem upperBound_d27 : UpperBound 27 276 := upperBound_plateau_276 (by norm_num) (by norm_num)
theorem upperBound_d28 : UpperBound 28 276 := upperBound_plateau_276 (by norm_num) (by norm_num)
theorem upperBound_d29 : UpperBound 29 276 := upperBound_plateau_276 (by norm_num) (by norm_num)
theorem upperBound_d30 : UpperBound 30 276 := upperBound_plateau_276 (by norm_num) (by norm_num)
theorem upperBound_d31 : UpperBound 31 276 := upperBound_plateau_276 (by norm_num) (by norm_num)
theorem upperBound_d32 : UpperBound 32 276 := upperBound_plateau_276 (by norm_num) (by norm_num)
theorem upperBound_d33 : UpperBound 33 276 := upperBound_plateau_276 (by norm_num) (by norm_num)
theorem upperBound_d34 : UpperBound 34 276 := upperBound_plateau_276 (by norm_num) (by norm_num)
theorem upperBound_d35 : UpperBound 35 276 := upperBound_plateau_276 (by norm_num) (by norm_num)
theorem upperBound_d36 : UpperBound 36 276 := upperBound_plateau_276 (by norm_num) (by norm_num)
theorem upperBound_d37 : UpperBound 37 276 := upperBound_plateau_276 (by norm_num) (by norm_num)
theorem upperBound_d38 : UpperBound 38 276 := upperBound_plateau_276 (by norm_num) (by norm_num)
theorem upperBound_d39 : UpperBound 39 276 := upperBound_plateau_276 (by norm_num) (by norm_num)
theorem upperBound_d40 : UpperBound 40 276 := upperBound_plateau_276 (by norm_num) (by norm_num)
theorem upperBound_d41 : UpperBound 41 276 := upperBound_plateau_276 (by norm_num) (by norm_num)

theorem upperBound_d42 : UpperBound 42 288 := by
  refine upperBound_via_neumann (by norm_num) (by norm_num) fun q hq3 hqodd => ?_
  by_cases hq3_eq : q = 3
  · subst hq3_eq; exact a13_bound_nat (by norm_num) (by norm_num)
  · by_cases hq5_eq : q = 5
    · subst hq5_eq
      have h := glazyrin_yu_plateau (by norm_num : 3 ≤ 5) (by norm_num : 3 ≤ 42) (by norm_num)
      intro m x hx; exact le_trans (h m x hx) (by norm_num)
    · have hq7 : 7 ≤ q := by rcases hqodd with ⟨t, ht⟩; omega
      exact relative_bound_mono_nat (by norm_num) (by norm_num) hq7 (by norm_num) (by norm_num)

theorem upperBound_d43 : UpperBound 43 344 := by
  refine upperBound_via_neumann (by norm_num) (by norm_num) fun q hq3 hqodd => ?_
  by_cases hq3_eq : q = 3
  · subst hq3_eq; exact a13_bound_nat (by norm_num) (by norm_num)
  · by_cases hq5_eq : q = 5
    · subst hq5_eq
      have h := glazyrin_yu_plateau (by norm_num : 3 ≤ 5) (by norm_num : 3 ≤ 43) (by norm_num)
      intro m x hx; exact le_trans (h m x hx) (by norm_num)
    · have hq7 : 7 ≤ q := by rcases hqodd with ⟨t, ht⟩; omega
      exact relative_bound_mono_nat (by norm_num) (by norm_num) hq7 (by norm_num) (by norm_num)

/-! ## Lower Bound Witnesses (`d = 2..14`) -/

private lemma lowerBound_embed {d d' m : ℕ} (hd : d ≤ d') (h : LowerBound d m) :
    LowerBound d' m := by
  rcases h with ⟨x, hx⟩
  rcases isEquiangular_to_with hx with ⟨a, ha1, hnorm, hip⟩
  let hxw : IsEquiangularWith a x := ⟨hnorm, hip⟩
  refine ⟨fun i => embedVec hd (x i), ?_⟩
  have hxw' := embedVec_isEquiangularWith hd hxw
  exact ⟨hxw'.1, ⟨a, ha1, fun i j hij => hxw'.2 i j hij⟩⟩

private lemma norm_eq_one_of_sq {E : Type*} [NormedAddCommGroup E] {v : E} (h : ‖v‖ ^ 2 = 1) :
    ‖v‖ = 1 := by
  have hnn : 0 ≤ ‖v‖ := norm_nonneg v
  nlinarith

theorem lowerBound_d2 : LowerBound 2 3 := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i =>
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun k =>
      match i, k with
      | 0, 0 => 1 | 0, 1 => 0
      | 1, 0 => -(1 / 2) | 1, 1 => Real.sqrt 3 / 2
      | 2, 0 => -(1 / 2) | 2, 1 => -(Real.sqrt 3 / 2)
  refine ⟨x, fun i => ?_, ⟨1 / 2, by norm_num, fun i j hij => ?_⟩⟩
  · apply norm_eq_one_of_sq
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, x] <;> norm_num <;>
      (ring_nf; rw [h3]; norm_num)
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    have h3 : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = Real.sqrt 3 ^ 2 / 4 := by ring
        _ = 3 / 4 := by rw [hsq]
    fin_cases i <;> fin_cases j <;> simp_all [dotProduct, Fin.sum_univ_two, x] <;> norm_num

theorem lowerBound_d3 : LowerBound 3 6 := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let r : ℝ := Real.sqrt (1 + φ ^ 2)
  have hφ2 : φ ^ 2 = φ + 1 := by
    dsimp [φ]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [h5]; ring
  have hr2 : r ^ 2 = 1 + φ ^ 2 := Real.sq_sqrt (by positivity)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let raw (i : Fin 6) (k : Fin 3) : ℝ :=
    match i, k with
    | 0, 0 => 1 | 0, 1 => φ | 0, 2 => 0
    | 1, 0 => 1 | 1, 1 => -φ | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => φ
    | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => -φ
    | 4, 0 => φ | 4, 1 => 0 | 4, 2 => 1
    | 5, 0 => -φ | 5, 1 => 0 | 5, 2 => 1
  let x : Fin 6 → EuclideanSpace ℝ (Fin 3) := fun i =>
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun k => raw i k / r
  have hlt1 : φ / r ^ 2 < 1 := by
    rw [div_lt_one (by positivity), hr2]
    have : 0 < φ ^ 2 - φ + 1 := by nlinarith [hφ2]
    nlinarith [hφ2]
  refine ⟨x, fun i => ?_, ⟨φ / r ^ 2, hlt1, fun i j hij => ?_⟩⟩
  · apply norm_eq_one_of_sq
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, x, raw] <;>
      field_simp [hr_pos.ne'] <;> rw [hr2] <;> ring
  · have hpos : 0 ≤ φ := by dsimp [φ]; positivity
    have hinv : 0 ≤ r ^ 2 := by positivity
    have habs_neg : |-φ| = φ := by rw [abs_neg, abs_of_nonneg hpos]
    have habs_pos : |φ| = φ := abs_of_nonneg hpos
    have hneg : 1 - φ ^ 2 = -φ := by linarith [hφ2]
    have hraw_ip : ∀ i j : Fin 6, i ≠ j →
        |raw j 0 * raw i 0 + raw j 1 * raw i 1 + raw j 2 * raw i 2| = φ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | (dsimp [raw]
           ring_nf
           try rw [show 1 - φ ^ 2 = -φ from hneg]
           simp [habs_neg, habs_pos])
    have hx_apply : ∀ i k, x i k = raw i k / r := fun _ _ => rfl
    have hx_ip : ⟪x i, x j⟫ = (raw j 0 * raw i 0 + raw j 1 * raw i 1 + raw j 2 * raw i 2) / r ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, Fin.sum_univ_three, hx_apply]
      ring
    rw [hx_ip, abs_div, abs_of_nonneg hinv, hraw_ip i j hij]

theorem lowerBound_d4 : LowerBound 4 6 := lowerBound_embed (by omega) lowerBound_d3

/-- Helper: project `m` unit vectors orthogonal to `1 ∈ ℝ^N` into `ℝ^{N - 1}`. -/
private lemma lowerBound_orth_one {N m : ℕ} (hN : 2 ≤ N)
    (v : Fin m → EuclideanSpace ℝ (Fin N)) (hv_norm : ∀ i, ‖v i‖ = 1)
    (hv_sum : ∀ i, ∑ k : Fin N, v i k = 0)
    (a : ℝ) (ha1 : a < 1) (hv_ip : ∀ i j : Fin m, i ≠ j → |⟪v i, v j⟫| = a) :
    LowerBound (N - 1) m := by
  let ones : EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm fun _ => 1
  have hones_ne : ones ≠ 0 := by
    intro h
    have h0 := congrArg (fun f : EuclideanSpace ℝ (Fin N) => f ⟨0, by omega⟩) h
    simp [ones] at h0
  let S := Submodule.span ℝ ({ones} : Set (EuclideanSpace ℝ (Fin N)))
  let K := Sᗮ
  have hfin : Module.finrank ℝ K = N - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    have hS : Module.finrank ℝ S = 1 := finrank_span_singleton hones_ne
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
    rw [hS, hE] at hsum
    exact Nat.eq_sub_of_add_eq' hsum
  have hv_mem : ∀ i : Fin m, v i ∈ K := by
    intro i
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨t, rfl⟩
    rw [inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, ones]
    simpa [mul_one] using mul_eq_zero_of_right t (hv_sum i)
  let b := stdOrthonormalBasis ℝ K
  let u (i : Fin m) : EuclideanSpace ℝ (Fin (N - 1)) :=
    (WithLp.equiv 2 (Fin (N - 1) → ℝ)).symm fun k => b.repr ⟨v i, hv_mem i⟩ ⟨k.1, by omega⟩
  have hu_ip : ∀ i j : Fin m, ⟪u i, u j⟫ = ⟪v i, v j⟫ := by
    intro i j
    have h1 : ⟪u i, u j⟫ = ⟪b.repr ⟨v i, hv_mem i⟩, b.repr ⟨v j, hv_mem j⟩⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, u]
      refine Finset.sum_nbij' (fun k => ⟨k.1, by omega⟩) (fun k => ⟨k.1, by omega⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    rw [h1, b.repr.inner_map_map]
    rfl
  refine ⟨u, fun i => ?_, ⟨a, ha1, fun i j hij => ?_⟩⟩
  · apply norm_eq_one_of_sq
    rw [← real_inner_self_eq_norm_sq, hu_ip i i, real_inner_self_eq_norm_sq, hv_norm i]
    norm_num
  · rw [hu_ip i j]; exact hv_ip i j hij

theorem lowerBound_d5 : LowerBound 5 10 := by
  let P := Finset.powersetCard 2 (Finset.univ : Finset (Fin 5))
  have hP : P.card = 10 := by
    dsimp [P]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  let e := P.equivFin.trans (finCongr hP)
  let r : ℝ := Real.sqrt 6
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : r ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  let v (i : Fin 10) : EuclideanSpace ℝ (Fin 6) :=
    (WithLp.equiv 2 (Fin 6 → ℝ)).symm
      (Fin.cases (1 / r) fun k => if k ∈ (e.symm i).1 then 1 / r else -(1 / r))
  have hv_sum : ∀ i : Fin 10, ∑ k : Fin 6, v i k = 0 := by
    intro i
    have hA : (e.symm i).1.card = 2 := (Finset.mem_powersetCard.mp (e.symm i).2).2
    rw [Fin.sum_univ_succ]
    have h0 : v i 0 = 1 / r := rfl
    have htail : ∑ k : Fin 5, v i k.succ =
        ∑ k : Fin 5, (2 * (if k ∈ (e.symm i).1 then (1 : ℝ) else 0) - 1) / r := by
      refine Finset.sum_congr rfl fun k _ => ?_
      change (if k ∈ (e.symm i).1 then 1 / r else -(1 / r)) = _
      split_ifs <;> ring
    rw [h0, htail, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    have hfil : Finset.univ.filter (fun k : Fin 5 => k ∈ (e.symm i).1) = (e.symm i).1 := by
      ext k; simp
    rw [hfil, hA]
    simp [Finset.card_univ, Fintype.card_fin]
    ring
  have hv_norm : ∀ i : Fin 10, ‖v i‖ = 1 := by
    intro i
    apply norm_eq_one_of_sq
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    have hterm : ∀ k : Fin 6, v i k * v i k = 1 / 6 := by
      intro k
      refine Fin.cases ?_ ?_ k
      · change (1 / r) * (1 / r) = 1 / 6; field_simp [hr_pos.ne']; rw [hr2]
      · intro k'
        change (if k' ∈ (e.symm i).1 then 1 / r else -(1 / r)) *
            (if k' ∈ (e.symm i).1 then 1 / r else -(1 / r)) = 1 / 6
        split_ifs <;> field_simp [hr_pos.ne'] <;> rw [hr2]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hv_ip : ∀ i j : Fin 10, i ≠ j → |⟪v i, v j⟫| = 1 / 3 := by
    intro i j hij
    let A := (e.symm i).1
    let B := (e.symm j).1
    have hA : A.card = 2 := (Finset.mem_powersetCard.mp (e.symm i).2).2
    have hB : B.card = 2 := (Finset.mem_powersetCard.mp (e.symm j).2).2
    have hAB_ne : A ≠ B := fun h => hij (e.symm.injective (Subtype.ext h))
    have hAB_le : (A ∩ B).card ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ (A ∩ B).card := by omega
      have hsubA : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hsubB : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hAB_ne (hsubA.symm.trans hsubB)
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    rw [Fin.sum_univ_succ]
    have h0 : v j 0 * v i 0 = 1 / 6 := by
      change (1 / r) * (1 / r) = 1 / 6; field_simp [hr_pos.ne']; rw [hr2]
    have htail : ∑ k : Fin 5, v j k.succ * v i k.succ =
        (4 * ((A ∩ B).card : ℝ) - 3) / 6 := by
      have hterm : ∀ k : Fin 5, v j k.succ * v i k.succ =
          (4 * (if k ∈ A ∩ B then (1 : ℝ) else 0) -
            2 * (if k ∈ A then 1 else 0) -
            2 * (if k ∈ B then 1 else 0) + 1) / 6 := by
        intro k
        change (if k ∈ B then 1 / r else -(1 / r)) * (if k ∈ A then 1 / r else -(1 / r)) = _
        by_cases hkA : k ∈ A <;> by_cases hkB : k ∈ B <;>
          simp [hkA, hkB, Finset.mem_inter] <;> field_simp [hr_pos.ne'] <;> rw [hr2] <;> ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_boole]
      have f1 : Finset.univ.filter (fun k : Fin 5 => k ∈ A ∩ B) = A ∩ B := by ext k; simp
      have f2 : Finset.univ.filter (fun k : Fin 5 => k ∈ A) = A := by ext k; simp
      have f3 : Finset.univ.filter (fun k : Fin 5 => k ∈ B) = B := by ext k; simp
      rw [f1, f2, f3, hA, hB]
      simp [Finset.card_univ, Fintype.card_fin]
      ring
    rw [h0, htail]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hAB_le with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  exact lowerBound_orth_one (by norm_num : 2 ≤ 6) v hv_norm hv_sum (1 / 3) (by norm_num) hv_ip

theorem lowerBound_d6 : LowerBound 6 16 := by
  let e := Fintype.equivFin (Fin 4 → Bool)
  have hcard : Fintype.card (Fin 4 → Bool) = 16 := by decide
  let e16 := e.trans (finCongr hcard)
  let r : ℝ := Real.sqrt 6
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : r ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  let sgn (b : Bool) : ℝ := if b then 1 else -1
  let v (i : Fin 16) : EuclideanSpace ℝ (Fin 6) :=
    (WithLp.equiv 2 (Fin 6 → ℝ)).symm fun k =>
      let f := e16.symm i
      match k with
      | 0 => 1 / r
      | 1 => sgn (f 0) / r
      | 2 => sgn (f 1) / r
      | 3 => sgn (f 2) / r
      | 4 => sgn (f 3) / r
      | 5 => (sgn (f 0) * sgn (f 1) * sgn (f 2) * sgn (f 3)) / r
  refine ⟨v, fun i => ?_, ⟨1 / 3, by norm_num, fun i j hij => ?_⟩⟩
  · apply norm_eq_one_of_sq
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_six, ← sq]
    change (1 / r) ^ 2 + (sgn (e16.symm i 0) / r) ^ 2 + (sgn (e16.symm i 1) / r) ^ 2 +
      (sgn (e16.symm i 2) / r) ^ 2 + (sgn (e16.symm i 3) / r) ^ 2 +
      ((sgn (e16.symm i 0) * sgn (e16.symm i 1) * sgn (e16.symm i 2) * sgn (e16.symm i 3)) / r) ^ 2 = 1
    have hs : ∀ b : Bool, sgn b ^ 2 = 1 := fun b => by cases b <;> simp [sgn]
    simp only [div_pow, one_pow]
    field_simp [hr_pos.ne']
    calc 1 + sgn (e16.symm i 0) ^ 2 + sgn (e16.symm i 1) ^ 2 + sgn (e16.symm i 2) ^ 2 +
          sgn (e16.symm i 3) ^ 2 +
          sgn (e16.symm i 0) ^ 2 * sgn (e16.symm i 1) ^ 2 * sgn (e16.symm i 2) ^ 2 * sgn (e16.symm i 3) ^ 2
        = 6 := by rw [hs, hs, hs, hs]; norm_num
      _ = r ^ 2 := hr2.symm
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_six]
    let f := e16.symm i
    let g := e16.symm j
    change |(1 / r) * (1 / r) + (sgn (g 0) / r) * (sgn (f 0) / r) +
      (sgn (g 1) / r) * (sgn (f 1) / r) + (sgn (g 2) / r) * (sgn (f 2) / r) +
      (sgn (g 3) / r) * (sgn (f 3) / r) +
      ((sgn (g 0) * sgn (g 1) * sgn (g 2) * sgn (g 3)) / r) *
        ((sgn (f 0) * sgn (f 1) * sgn (f 2) * sgn (f 3)) / r)| = 1 / 3
    have hfg : f ≠ g := fun h => hij (e16.symm.injective h)
    have hne : ∃ t : Fin 4, f t ≠ g t := by
      by_contra hall; push Not at hall; exact hfg (funext hall)
    let s0 := sgn (g 0) * sgn (f 0)
    let s1 := sgn (g 1) * sgn (f 1)
    let s2 := sgn (g 2) * sgn (f 2)
    let s3 := sgn (g 3) * sgn (f 3)
    have hprod : (1 / r) * (1 / r) + (sgn (g 0) / r) * (sgn (f 0) / r) +
        (sgn (g 1) / r) * (sgn (f 1) / r) + (sgn (g 2) / r) * (sgn (f 2) / r) +
        (sgn (g 3) / r) * (sgn (f 3) / r) +
        ((sgn (g 0) * sgn (g 1) * sgn (g 2) * sgn (g 3)) / r) *
          ((sgn (f 0) * sgn (f 1) * sgn (f 2) * sgn (f 3)) / r) =
        (1 + s0 + s1 + s2 + s3 + s0 * s1 * s2 * s3) / 6 := by
      dsimp [s0, s1, s2, s3]
      field_simp [hr_pos.ne']; rw [hr2]; ring
    rw [hprod]
    have hs_pm : ∀ b c : Bool, sgn c * sgn b = 1 ∨ sgn c * sgn b = -1 := by
      intro b c; cases b <;> cases c <;> simp [sgn]
    have hsq_eq : ∀ b c : Bool, sgn c * sgn b = 1 → b = c := by
      intro b c h; cases b <;> cases c <;> simp [sgn] at h ⊢; all_goals norm_num at h
    have hnot_all : ¬ (s0 = 1 ∧ s1 = 1 ∧ s2 = 1 ∧ s3 = 1) := by
      rintro ⟨h0, h1, h2, h3⟩
      rcases hne with ⟨t, ht⟩
      fin_cases t
      · exact ht (hsq_eq _ _ h0)
      · exact ht (hsq_eq _ _ h1)
      · exact ht (hsq_eq _ _ h2)
      · exact ht (hsq_eq _ _ h3)
    rcases hs_pm (f 0) (g 0) with h0 | h0 <;> rcases hs_pm (f 1) (g 1) with h1 | h1 <;>
      rcases hs_pm (f 2) (g 2) with h2 | h2 <;> rcases hs_pm (f 3) (g 3) with h3 | h3
    · exfalso; exact hnot_all ⟨h0, h1, h2, h3⟩
    all_goals
      dsimp [s0, s1, s2, s3]
      rw [h0, h1, h2, h3]
      norm_num

theorem lowerBound_d7 : LowerBound 7 28 := by
  let P := Finset.powersetCard 2 (Finset.univ : Finset (Fin 8))
  have hP : P.card = 28 := by
    dsimp [P]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  let e := P.equivFin.trans (finCongr hP)
  let r : ℝ := Real.sqrt 24
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : r ^ 2 = 24 := Real.sq_sqrt (by norm_num)
  let v (i : Fin 28) : EuclideanSpace ℝ (Fin 8) :=
    (WithLp.equiv 2 (Fin 8 → ℝ)).symm fun k =>
      if k ∈ (e.symm i).1 then 3 / r else -(1 / r)
  have hv_sum : ∀ i : Fin 28, ∑ k : Fin 8, v i k = 0 := by
    intro i
    have hA : (e.symm i).1.card = 2 := (Finset.mem_powersetCard.mp (e.symm i).2).2
    have htail : ∑ k : Fin 8, v i k =
        ∑ k : Fin 8, (4 * (if k ∈ (e.symm i).1 then (1 : ℝ) else 0) - 1) / r := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [v]; split_ifs <;> ring
    rw [htail, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    have hfil : Finset.univ.filter (fun k : Fin 8 => k ∈ (e.symm i).1) = (e.symm i).1 := by
      ext k; simp
    rw [hfil, hA]
    simp [Finset.card_univ, Fintype.card_fin]
    norm_num
  have hv_norm : ∀ i : Fin 28, ‖v i‖ = 1 := by
    intro i
    apply norm_eq_one_of_sq
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    have hA : (e.symm i).1.card = 2 := (Finset.mem_powersetCard.mp (e.symm i).2).2
    have hterm : ∀ k : Fin 8, v i k * v i k =
        (8 * (if k ∈ (e.symm i).1 then (1 : ℝ) else 0) + 1) / 24 := by
      intro k; dsimp [v]
      split_ifs <;> field_simp [hr_pos.ne'] <;> rw [hr2] <;> ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
    have hfil : Finset.univ.filter (fun k : Fin 8 => k ∈ (e.symm i).1) = (e.symm i).1 := by
      ext k; simp
    rw [hfil, hA]
    simp [Finset.card_univ, Fintype.card_fin]
    norm_num
  have hv_ip : ∀ i j : Fin 28, i ≠ j → |⟪v i, v j⟫| = 1 / 3 := by
    intro i j hij
    let A := (e.symm i).1
    let B := (e.symm j).1
    have hA : A.card = 2 := (Finset.mem_powersetCard.mp (e.symm i).2).2
    have hB : B.card = 2 := (Finset.mem_powersetCard.mp (e.symm j).2).2
    have hAB_ne : A ≠ B := fun h => hij (e.symm.injective (Subtype.ext h))
    have hAB_le : (A ∩ B).card ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ (A ∩ B).card := by omega
      have hsubA : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hsubB : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hAB_ne (hsubA.symm.trans hsubB)
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    have hterm : ∀ k : Fin 8, v j k * v i k =
        (16 * (if k ∈ A ∩ B then (1 : ℝ) else 0) -
          4 * (if k ∈ A then 1 else 0) -
          4 * (if k ∈ B then 1 else 0) + 1) / 24 := by
      intro k; dsimp [v]
      by_cases hkA : k ∈ A <;> by_cases hkB : k ∈ B <;>
        simp [A, B, hkA, hkB, Finset.mem_inter] <;> field_simp [hr_pos.ne'] <;> rw [hr2] <;> ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_boole]
    have f1 : Finset.univ.filter (fun k : Fin 8 => k ∈ A ∩ B) = A ∩ B := by ext k; simp
    have f2 : Finset.univ.filter (fun k : Fin 8 => k ∈ A) = A := by ext k; simp
    have f3 : Finset.univ.filter (fun k : Fin 8 => k ∈ B) = B := by ext k; simp
    rw [f1, f2, f3, hA, hB]
    simp [Finset.card_univ, Fintype.card_fin]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hAB_le with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  exact lowerBound_orth_one (by norm_num : 2 ≤ 8) v hv_norm hv_sum (1 / 3) (by norm_num) hv_ip

theorem lowerBound_d8 : LowerBound 8 28 := lowerBound_embed (by omega) lowerBound_d7
theorem lowerBound_d9 : LowerBound 9 28 := lowerBound_embed (by omega) lowerBound_d7
theorem lowerBound_d10 : LowerBound 10 28 := lowerBound_embed (by omega) lowerBound_d7
theorem lowerBound_d11 : LowerBound 11 28 := lowerBound_embed (by omega) lowerBound_d7
theorem lowerBound_d12 : LowerBound 12 28 := lowerBound_embed (by omega) lowerBound_d7
theorem lowerBound_d13 : LowerBound 13 28 := lowerBound_embed (by omega) lowerBound_d7
theorem lowerBound_d14 : LowerBound 14 28 := lowerBound_embed (by omega) lowerBound_d7

end LeapsInBounds.Proofs.EquiangularLines
