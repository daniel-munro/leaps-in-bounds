import LeapsInBounds.Statements.MatMulRank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Lower bound `R(⟨2, 2, m⟩) ≥ ⌈7m/2⌉` over `ℂ`

Formalization of Yaroslav Shitov's proof (August 2026,
DOI: 10.13140/RG.2.2.29432.61441) that `R(⟨2, 2, m⟩) ≥ ⌈7m/2⌉`, following the
simplified presentation (including Remark 4, avoiding quotient spaces) in
Jason Yang, *New lower bounds on tensor rank of `(2,n,m)` matrix multiplication
with GPT-6*, arXiv:2609.14393v1 (Section 2).

This proves `LeapsInBounds.MatMulRank.LowerBound 2 2 m ((7 * m + 1) / 2)` for
all `m : ℕ`, giving verified lower bounds for `matmul-rank-2-2-2` (7),
`matmul-rank-2-2-3` (11), `matmul-rank-2-2-4` (14), `matmul-rank-2-2-5` (18),
and `matmul-rank-2-2-6` (21).
-/

namespace LeapsInBounds.Proofs.MatMulRank22m

open LeapsInBounds.MatMulRank

/-- Avoiding finitely many values in `ℂ`: for any finite family of nonzero
affine functions `a t + b t * x`, there exists `x : ℂ` where all are nonzero. -/
private lemma exists_avoid_affine {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (h : ∀ t, a t ≠ 0 ∨ b t ≠ 0) :
    ∃ x : ℂ, ∀ t, a t + b t * x ≠ 0 := by
  classical
  have : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  let bad : Finset ℂ := Finset.univ.image (fun t => -(a t) / (b t))
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset bad
  refine ⟨x, fun t hzero => ?_⟩
  by_cases hb : b t = 0
  · rw [hb, zero_mul, add_zero] at hzero
    rcases h t with ha | hb'
    · exact ha hzero
    · exact hb' hb
  · apply hx
    refine Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ?_⟩
    rw [div_eq_iff hb]
    have hneg : b t * x = -(a t) := eq_neg_of_add_eq_zero_right hzero
    rw [mul_comm, hneg]

/-- Given a decomposition of `⟨2, 2, m⟩` of length `r` where every `u t` is
nonzero, find a rank-1 change of basis so that `α t (e_{0,0}) ≠ 0` for all `t`. -/
private lemma exists_normalized_bilinear {m r : ℕ}
    (u : Fin r → Fin 2 → Fin 2 → ℂ)
    (v : Fin r → Fin 2 → Fin m → ℂ)
    (w : Fin r → Fin m → Fin 2 → ℂ)
    (hd : IsDecomposition u v w)
    (hnu : ∀ t, u t 0 0 ≠ 0 ∨ u t 0 1 ≠ 0 ∨ u t 1 0 ≠ 0 ∨ u t 1 1 ≠ 0) :
    ∃ (α : Fin r → (Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] ℂ)
      (β : Fin r → (Fin 2 → Fin m → ℂ) →ₗ[ℂ] ℂ)
      (C : Fin r → Fin 2 → Fin m → ℂ),
      (∀ (A : Fin 2 → Fin 2 → ℂ) (B : Fin 2 → Fin m → ℂ) (i : Fin 2) (k : Fin m),
        ∑ t, α t A * β t B * C t i k = ∑ j : Fin 2, A i j * B j k) ∧
      (∀ t, α t (fun i j => if i = 0 ∧ j = 0 then 1 else 0) ≠ 0) := by
  have hfg : ∀ t, (u t 0 0 ≠ 0 ∨ u t 1 0 ≠ 0) ∨ (u t 0 1 ≠ 0 ∨ u t 1 1 ≠ 0) := by
    intro t
    rcases hnu t with h00 | h01 | h10 | h11
    · exact Or.inl (Or.inl h00)
    · exact Or.inr (Or.inl h01)
    · exact Or.inl (Or.inr h10)
    · exact Or.inr (Or.inr h11)
  classical
  let a₁ : Fin r → ℂ := fun t => if u t 0 0 ≠ 0 ∨ u t 1 0 ≠ 0 then u t 0 0 else u t 0 1
  let b₁ : Fin r → ℂ := fun t => if u t 0 0 ≠ 0 ∨ u t 1 0 ≠ 0 then u t 1 0 else u t 1 1
  have hab₁ : ∀ t, a₁ t ≠ 0 ∨ b₁ t ≠ 0 := by
    intro t
    dsimp only [a₁, b₁]
    split_ifs with h0
    · exact h0
    · rcases hfg t with h' | h'
      · exact (h0 h').elim
      · exact h'
  obtain ⟨x₀, hx₀⟩ := exists_avoid_affine a₁ b₁ hab₁
  let f : Fin r → ℂ := fun t => u t 0 0 + u t 1 0 * x₀
  let g : Fin r → ℂ := fun t => u t 0 1 + u t 1 1 * x₀
  have hfg₀ : ∀ t, f t ≠ 0 ∨ g t ≠ 0 := by
    intro t
    have hxt := hx₀ t
    dsimp only [a₁, b₁] at hxt
    split_ifs at hxt with h0
    · exact Or.inl hxt
    · exact Or.inr hxt
  obtain ⟨y₀, hy₀⟩ := exists_avoid_affine f g hfg₀
  -- Unipotent change of basis: S = [[1, 0], [x₀, 1]], T⁻¹ = [[1, y₀], [0, 1]].
  -- A' = S * A * T⁻¹, B' = T * B, C' = S⁻¹ * C.
  let mulA : (Fin 2 → Fin 2 → ℂ) → (Fin 2 → Fin 2 → ℂ) := fun A i j =>
    if i = 0 then
      if j = 0 then A 0 0 else A 0 0 * y₀ + A 0 1
    else
      if j = 0 then x₀ * A 0 0 + A 1 0 else (x₀ * A 0 0 + A 1 0) * y₀ + (x₀ * A 0 1 + A 1 1)
  let mulB : (Fin 2 → Fin m → ℂ) → (Fin 2 → Fin m → ℂ) := fun B j k =>
    if j = 0 then B 0 k - y₀ * B 1 k else B 1 k
  let α : Fin r → (Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] ℂ := fun t =>
    { toFun := fun A => ∑ i : Fin 2, ∑ j : Fin 2, u t i j * mulA A i j
      map_add' := fun A₁ A₂ => by
        simp only [Fin.sum_univ_two, Fin.isValue, mulA, Pi.add_apply, one_ne_zero, ↓reduceIte]
        ring
      map_smul' := fun c A => by
        simp only [Fin.sum_univ_two, Fin.isValue, mulA, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, one_ne_zero, ↓reduceIte]
        ring }
  let β : Fin r → (Fin 2 → Fin m → ℂ) →ₗ[ℂ] ℂ := fun t =>
    { toFun := fun B => ∑ j : Fin 2, ∑ k : Fin m, v t j k * mulB B j k
      map_add' := fun B₁ B₂ => by
        simp only [Fin.sum_univ_two, Fin.isValue, mulB, Pi.add_apply, one_ne_zero, ↓reduceIte,
          ← Finset.sum_add_distrib]
        congr 1; ext k; ring
      map_smul' := fun c B => by
        simp only [Fin.sum_univ_two, Fin.isValue, mulB, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, one_ne_zero, ↓reduceIte, mul_add, Finset.mul_sum]
        congr 1 <;> congr 1 <;> ext k <;> ring }
  let C : Fin r → Fin 2 → Fin m → ℂ := fun t i k =>
    if i = 0 then w t k 0 else -x₀ * w t k 0 + w t k 1
  refine ⟨α, β, C, ?_, ?_⟩
  · intro A B i k
    have hraw : ∀ (A' : Fin 2 → Fin 2 → ℂ) (B' : Fin 2 → Fin m → ℂ) (i' : Fin 2) (k' : Fin m),
        ∑ t : Fin r, (∑ a : Fin 2, ∑ b : Fin 2, u t a b * A' a b) *
          (∑ b' : Fin 2, ∑ c : Fin m, v t b' c * B' b' c) * w t k' i' =
          ∑ b : Fin 2, A' i' b * B' b k' := by
      intro A' B' i' k'
      have hexpand : ∑ t : Fin r, (∑ a : Fin 2, ∑ b : Fin 2, u t a b * A' a b) *
            (∑ b' : Fin 2, ∑ c : Fin m, v t b' c * B' b' c) * w t k' i' =
          ∑ a : Fin 2, ∑ b : Fin 2, ∑ b' : Fin 2, ∑ c : Fin m,
            A' a b * B' b' c * (∑ t : Fin r, u t a b * v t b' c * w t k' i') := by
        have hstep : ∀ t : Fin r,
            (∑ a : Fin 2, ∑ b : Fin 2, u t a b * A' a b) *
              (∑ b' : Fin 2, ∑ c : Fin m, v t b' c * B' b' c) * w t k' i' =
            ∑ a : Fin 2, ∑ b : Fin 2, ∑ b' : Fin 2, ∑ c : Fin m,
              A' a b * B' b' c * (u t a b * v t b' c * w t k' i') := by
          intro t
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => by ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.mul_sum]
      rw [hexpand]
      simp_rw [show ∀ a b b' c, ∑ t : Fin r, u t a b * v t b' c * w t k' i' = if b = b' ∧ c = k' ∧ i' = a then 1 else 0 from fun a b b' c => hd a b b' c k' i']
      simp only [mul_ite, mul_one, mul_zero]
      have h1 : ∀ a b b', (∑ c : Fin m, if b = b' ∧ c = k' ∧ i' = a then A' a b * B' b' c else 0) =
          if b = b' ∧ i' = a then A' a b * B' b' k' else 0 := by
        intro a b b'
        by_cases hcond : b = b' ∧ i' = a
        · rcases hcond with ⟨rfl, rfl⟩
          simp
        · rw [ite_eq_right_iff.mpr (fun h => (hcond h).elim)]
          apply Finset.sum_eq_zero
          intro c _
          exact ite_eq_right_iff.mpr fun ⟨h1, _, h3⟩ => (hcond ⟨h1, h3⟩).elim
      simp_rw [h1]
      have h2 : ∀ a b, (∑ b' : Fin 2, if b = b' ∧ i' = a then A' a b * B' b' k' else 0) =
          if i' = a then A' a b * B' b k' else 0 := by
        intro a b
        by_cases ha : i' = a
        · subst ha
          simp
        · rw [ite_eq_right_iff.mpr (fun h => (ha h).elim)]
          apply Finset.sum_eq_zero
          intro b' _
          exact ite_eq_right_iff.mpr fun ⟨_, h3⟩ => (ha h3).elim
      simp_rw [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp
    have h0 := hraw (mulA A) (mulB B) 0 k
    have h1 := hraw (mulA A) (mulB B) 1 k
    fin_cases i
    · change ∑ t : Fin r, (∑ a : Fin 2, ∑ b : Fin 2, u t a b * mulA A a b) *
          (∑ b' : Fin 2, ∑ c : Fin m, v t b' c * mulB B b' c) * w t k 0 =
          ∑ j : Fin 2, A 0 j * B j k
      rw [h0]
      simp only [Fin.sum_univ_two, Fin.isValue, mulA, mulB, one_ne_zero, ↓reduceIte]
      ring
    · change ∑ t : Fin r, α t A * β t B * C t 1 k = ∑ j : Fin 2, A 1 j * B j k
      have hsplit : ∑ t : Fin r, α t A * β t B * C t 1 k =
          -x₀ * (∑ t : Fin r, (∑ a : Fin 2, ∑ b : Fin 2, u t a b * mulA A a b) *
              (∑ b' : Fin 2, ∑ c : Fin m, v t b' c * mulB B b' c) * w t k 0) +
          (∑ t : Fin r, (∑ a : Fin 2, ∑ b : Fin 2, u t a b * mulA A a b) *
              (∑ b' : Fin 2, ∑ c : Fin m, v t b' c * mulB B b' c) * w t k 1) := by
        simp only [α, β, C, LinearMap.coe_mk, AddHom.coe_mk, one_ne_zero, ↓reduceIte,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1; ext t; ring
      rw [hsplit, h0, h1]
      simp only [Fin.sum_univ_two, Fin.isValue, mulA, mulB, one_ne_zero, ↓reduceIte]
      ring
  · intro t
    have hyt := hy₀ t
    dsimp only [f, g] at hyt
    convert hyt using 1
    simp only [α, LinearMap.coe_mk, AddHom.coe_mk, mulA, Fin.sum_univ_two, Fin.isValue,
      one_ne_zero, and_self, and_false, false_and, ↓reduceIte]
    ring

/-- Core dimension-counting proof: if a normalized bilinear algorithm of length
`r` exists for `⟨2, 2, m⟩` over `ℂ` with `α t e_{0,0} ≠ 0` for all `t`, then
`7 * m ≤ 2 * r`. -/
private lemma seven_mul_le_two_mul_of_normalized {m r : ℕ}
    (α : Fin r → (Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] ℂ)
    (β : Fin r → (Fin 2 → Fin m → ℂ) →ₗ[ℂ] ℂ)
    (C : Fin r → Fin 2 → Fin m → ℂ)
    (hAB : ∀ (A : Fin 2 → Fin 2 → ℂ) (B : Fin 2 → Fin m → ℂ) (i : Fin 2) (k : Fin m),
      ∑ t, α t A * β t B * C t i k = ∑ j : Fin 2, A i j * B j k)
    (hα00 : ∀ t, α t (fun i j => if i = 0 ∧ j = 0 then 1 else 0) ≠ 0) :
    7 * m ≤ 2 * r := by
  let e00 : Fin 2 → Fin 2 → ℂ := fun i j => if i = 0 ∧ j = 0 then 1 else 0
  let e10 : Fin 2 → Fin 2 → ℂ := fun i j => if i = 1 ∧ j = 0 then 1 else 0
  let e01 : Fin 2 → Fin 2 → ℂ := fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let id2 : Fin 2 → Fin 2 → ℂ := fun i j => if i = j then 1 else 0
  let ι : (Fin m → ℂ) →ₗ[ℂ] (Fin 2 → Fin m → ℂ) :=
    { toFun := fun u i k => if i = 1 then u k else 0
      map_add' := fun u₁ u₂ => by ext i k; by_cases h : i = 1 <;> simp [h]
      map_smul' := fun c u => by ext i k; by_cases h : i = 1 <;> simp [h] }
  let ιTop : (Fin m → ℂ) →ₗ[ℂ] (Fin 2 → Fin m → ℂ) :=
    { toFun := fun u i k => if i = 0 then u k else 0
      map_add' := fun u₁ u₂ => by ext i k; by_cases h : i = 0 <;> simp [h]
      map_smul' := fun c u => by ext i k; by_cases h : i = 0 <;> simp [h] }
  let W : (Fin r → ℂ) →ₗ[ℂ] (Fin 2 × Fin m → ℂ) :=
    { toFun := fun x p => ∑ t : Fin r, x t * C t p.1 p.2
      map_add' := fun x₁ x₂ => by ext p; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext p; simp [mul_assoc, Finset.mul_sum] }
  have hW_surj : Function.Surjective W := by
    intro M
    refine ⟨fun t => α t id2 * β t (fun i k => M (i, k)), ?_⟩
    ext ⟨i, k⟩
    change ∑ t : Fin r, α t id2 * β t (fun i k => M (i, k)) * C t i k = M (i, k)
    rw [hAB]
    fin_cases i <;> simp [id2]
  have hker_dim : Module.finrank ℂ (LinearMap.ker W) + 2 * m = r := by
    have hrn := LinearMap.finrank_range_add_finrank_ker W
    rw [LinearMap.range_eq_top.mpr hW_surj, finrank_top] at hrn
    simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hrn
    omega
  let κ₀ : (Fin m → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
    { toFun := fun u t => α t e00 * β t (ι u)
      map_add' := fun u₁ u₂ => by ext t; simp [mul_add]
      map_smul' := fun c u => by ext t; simp; ring }
  let κ₁ : (Fin m → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
    { toFun := fun u t => α t e10 * β t (ι u)
      map_add' := fun u₁ u₂ => by ext t; simp [mul_add]
      map_smul' := fun c u => by ext t; simp; ring }
  let μ : (Fin m → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
    { toFun := fun u t => α t e01 * β t (ι u) - α t e00 * β t (ιTop u)
      map_add' := fun u₁ u₂ => by ext t; simp; ring
      map_smul' := fun c u => by ext t; simp; ring }
  have hκ₀_mem : ∀ u, κ₀ u ∈ LinearMap.ker W := by
    intro u
    rw [LinearMap.mem_ker]
    ext ⟨i, k⟩
    change ∑ t : Fin r, α t e00 * β t (ι u) * C t i k = 0
    rw [hAB]
    fin_cases i <;> simp [e00, ι]
  have hκ₁_mem : ∀ u, κ₁ u ∈ LinearMap.ker W := by
    intro u
    rw [LinearMap.mem_ker]
    ext ⟨i, k⟩
    change ∑ t : Fin r, α t e10 * β t (ι u) * C t i k = 0
    rw [hAB]
    fin_cases i <;> simp [e10, ι]
  have hμ_mem : ∀ u, μ u ∈ LinearMap.ker W := by
    intro u
    rw [LinearMap.mem_ker]
    ext ⟨i, k⟩
    change ∑ t : Fin r, (α t e01 * β t (ι u) - α t e00 * β t (ιTop u)) * C t i k = 0
    simp only [sub_mul, Finset.sum_sub_distrib, hAB]
    fin_cases i <;> simp [e01, e00, ι, ιTop]
  have hβ_inj : ∀ u, (∀ t, β t (ι u) = 0) → u = 0 := by
    intro u hzero
    ext k
    have h1 := hAB id2 (ι u) 1 k
    simp only [hzero, mul_zero, zero_mul, Finset.sum_const_zero] at h1
    simp only [id2, ι, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two, Fin.isValue,
      one_ne_zero, ↓reduceIte, zero_mul, one_mul, zero_add] at h1
    exact h1.symm
  -- φ : U × U × U →ₗ[ℂ] ker W × ker W (Remark 4)
  let φ : (Fin m → ℂ) × (Fin m → ℂ) × (Fin m → ℂ) →ₗ[ℂ]
      LinearMap.ker W × LinearMap.ker W :=
    { toFun := fun p =>
        (⟨κ₁ p.1 + κ₀ p.2.1, Submodule.add_mem _ (hκ₁_mem p.1) (hκ₀_mem p.2.1)⟩,
         ⟨μ p.1 + κ₀ p.2.2, Submodule.add_mem _ (hμ_mem p.1) (hκ₀_mem p.2.2)⟩)
      map_add' := fun p q => by
        apply Prod.ext <;> apply Subtype.ext <;> ext t <;>
          (simp [κ₀, κ₁, μ]; ring)
      map_smul' := fun c p => by
        apply Prod.ext <;> apply Subtype.ext <;> ext t <;>
          simp [κ₀, κ₁, μ] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v, v'⟩ hzero
    have h1 : ∀ t, α t e10 * β t (ι u) + α t e00 * β t (ι v) = 0 := by
      intro t
      have := congr_arg (fun z => (z.1 : Fin r → ℂ) t) hzero
      simpa [φ, κ₁, κ₀] using this
    have h2 : ∀ t, α t e01 * β t (ι u) - α t e00 * β t (ιTop u) + α t e00 * β t (ι v') = 0 := by
      intro t
      have := congr_arg (fun z => (z.2 : Fin r → ℂ) t) hzero
      simpa [φ, μ, κ₀] using this
    have hcomb : ∀ t, α t e01 * β t (ι v) + α t e10 * β t (ιTop u) - α t e10 * β t (ι v') = 0 := by
      intro t
      have hmul : α t e00 * (α t e01 * β t (ι v) + α t e10 * β t (ιTop u) - α t e10 * β t (ι v')) = 0 := by
        calc α t e00 * (α t e01 * β t (ι v) + α t e10 * β t (ιTop u) - α t e10 * β t (ι v'))
            = α t e01 * (α t e10 * β t (ι u) + α t e00 * β t (ι v)) -
              α t e10 * (α t e01 * β t (ι u) - α t e00 * β t (ιTop u) + α t e00 * β t (ι v')) := by ring
          _ = α t e01 * 0 - α t e10 * 0 := by rw [h1 t, h2 t]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hmul).resolve_left (hα00 t)
    have hu : u = 0 := by
      ext k
      have hsum : ∑ t : Fin r, (α t e01 * β t (ι v) + α t e10 * β t (ιTop u) -
          α t e10 * β t (ι v')) * C t 1 k = 0 := by
        apply Finset.sum_eq_zero
        intro t _
        rw [hcomb t, zero_mul]
      simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hAB] at hsum
      simp only [e01, e10, ι, ιTop, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two, Fin.isValue,
        one_ne_zero, zero_ne_one, and_false, and_true, and_self, ↓reduceIte, zero_mul, one_mul,
        add_zero, zero_add, sub_zero] at hsum
      exact hsum
    subst hu
    have hv : v = 0 := hβ_inj v fun t => by
      have ht := h1 t
      simp only [map_zero, mul_zero, zero_add] at ht
      exact (mul_eq_zero.mp ht).resolve_left (hα00 t)
    have hv' : v' = 0 := hβ_inj v' fun t => by
      have ht := h2 t
      simp only [map_zero, mul_zero, sub_self, zero_add] at ht
      exact (mul_eq_zero.mp ht).resolve_left (hα00 t)
    simp [hv, hv']
  have hdim := LinearMap.finrank_le_finrank_of_injective hφ_inj
  simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at hdim
  omega

/-- General theorem: for every `m : ℕ`, any decomposition of `⟨2, 2, m⟩` over
`ℂ` of length `r` satisfies `7 * m ≤ 2 * r`. -/
theorem seven_mul_le_two_mul {m r : ℕ} (hd : HasDecomposition 2 2 m r) :
    7 * m ≤ 2 * r := by
  classical
  rcases hd with ⟨u, v, w, hdecomp⟩
  let P : Fin r → Prop := fun t => u t 0 0 ≠ 0 ∨ u t 0 1 ≠ 0 ∨ u t 1 0 ≠ 0 ∨ u t 1 1 ≠ 0
  let S : Finset (Fin r) := Finset.univ.filter P
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let u' : Fin S.card → Fin 2 → Fin 2 → ℂ := fun t => u (e t).val
  let v' : Fin S.card → Fin 2 → Fin m → ℂ := fun t => v (e t).val
  let w' : Fin S.card → Fin m → Fin 2 → ℂ := fun t => w (e t).val
  have hd' : IsDecomposition u' v' w' := by
    intro i j j' k k' i'
    rw [← hdecomp i j j' k k' i']
    calc ∑ t : Fin S.card, u' t i j * v' t j' k * w' t k' i'
        = ∑ t : S, u t.val i j * v t.val j' k * w t.val k' i' := by
          exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ t ∈ S, u t i j * v t j' k * w t k' i' := by
          exact Finset.sum_coe_sort S (fun t => u t i j * v t j' k * w t k' i')
      _ = ∑ t : Fin r, u t i j * v t j' k * w t k' i' := by
          apply Finset.sum_subset (Finset.subset_univ S)
          intro t _ ht
          have hnotP : ¬ P t := by
            intro hP
            exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hP⟩)
          have hu0 : u t i j = 0 := by
            fin_cases i <;> fin_cases j <;> simp only [P, not_or, not_not] at hnotP ⊢ <;>
              tauto
          simp [hu0]
  have hnu' : ∀ t, u' t 0 0 ≠ 0 ∨ u' t 0 1 ≠ 0 ∨ u' t 1 0 ≠ 0 ∨ u' t 1 1 ≠ 0 := by
    intro t
    exact (Finset.mem_filter.mp (e t).property).2
  obtain ⟨α, β, C, hAB, hα00⟩ := exists_normalized_bilinear u' v' w' hd' hnu'
  have hbound := seven_mul_le_two_mul_of_normalized α β C hAB hα00
  have hcard : S.card ≤ r := by
    simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin r)) P
  omega

/-- General lower bound `R(⟨2, 2, m⟩) ≥ ⌈7m/2⌉` over `ℂ`. -/
theorem lower_bound_22m (m : ℕ) : LowerBound 2 2 m ((7 * m + 1) / 2) := by
  intro r hd
  have h := seven_mul_le_two_mul hd
  omega

theorem lower_2_2_2 : LowerBound 2 2 2 7 := lower_bound_22m 2
theorem lower_2_2_3 : LowerBound 2 2 3 11 := lower_bound_22m 3
theorem lower_2_2_4 : LowerBound 2 2 4 14 := lower_bound_22m 4
theorem lower_2_2_5 : LowerBound 2 2 5 18 := lower_bound_22m 5
theorem lower_2_2_6 : LowerBound 2 2 6 21 := lower_bound_22m 6

end LeapsInBounds.Proofs.MatMulRank22m
