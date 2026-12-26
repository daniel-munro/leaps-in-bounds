module
public import LeapsInBounds.Proofs.BookRamsey717.Cycle
public import LeapsInBounds.Proofs.BookRamseyClasses.Graph
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
@[expose] public section
open Polynomial Matrix Finset Module LeapsInBounds.BookRamsey
namespace LeapsInBounds.Proofs.BookRamsey717
theorem trace_split {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (f : V →ₗ[ℚ] V) (N N1 N2 : Submodule ℚ V) (h : ∀ x ∈ N, f x ∈ N) (h1 : ∀ x ∈ N1, f x ∈ N1)
    (h2 : ∀ x ∈ N2, f x ∈ N2) (dj : Disjoint N1 N2) (sup : N1 ⊔ N2 = N) :
    LinearMap.trace ℚ N (f.restrict h)
      = LinearMap.trace ℚ N1 (f.restrict h1) + LinearMap.trace ℚ N2 (f.restrict h2) := by
  have l1 : N1 ≤ N := sup ▸ le_sup_left
  have l2 : N2 ≤ N := sup ▸ le_sup_right
  let e0 : (N1 × N2) →ₗ[ℚ] N := LinearMap.coprod (Submodule.inclusion l1) (Submodule.inclusion l2)
  have val : ∀ z : N1 × N2, (e0 z : V) = (z.1 : V) + (z.2 : V) := fun z => rfl
  have inj : Function.Injective e0 := by
    refine (injective_iff_map_eq_zero e0).mpr fun z hz => ?_
    have s : (z.1 : V) + (z.2 : V) = 0 := by rw [← val, hz]; rfl
    have m : (z.1 : V) ∈ N2 := by
      rw [eq_neg_of_add_eq_zero_left s]
      exact N2.neg_mem z.2.2
    have a : (z.1 : V) = 0 := Submodule.disjoint_def.mp dj _ z.1.2 m
    rw [a, zero_add] at s
    exact Prod.ext (Subtype.ext a) (Subtype.ext s)
  have sur : Function.Surjective e0 := by
    intro x
    have m : (x : V) ∈ N1 ⊔ N2 := sup ▸ x.2
    obtain ⟨a, ha, b, hb, q⟩ := Submodule.mem_sup.mp m
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext q⟩
  let e := LinearEquiv.ofBijective e0 ⟨inj, sur⟩
  have c : f.restrict h = e.conj ((f.restrict h1).prodMap (f.restrict h2)) := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    refine Subtype.ext ?_
    show f (e0 z : V) = (e0 _ : V)
    rw [val, val, map_add]
    rfl
  rw [c, LinearMap.trace_conj', LinearMap.trace_prodMap']
theorem trace_compl {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (f : V →ₗ[ℚ] V) (N1 N2 : Submodule ℚ V) (h1 : ∀ x ∈ N1, f x ∈ N1)
    (h2 : ∀ x ∈ N2, f x ∈ N2) (c : IsCompl N1 N2) :
    LinearMap.trace ℚ V f
      = LinearMap.trace ℚ N1 (f.restrict h1) + LinearMap.trace ℚ N2 (f.restrict h2) := by
  set e := Submodule.prodEquivOfIsCompl N1 N2 c with he
  have q : f = e.conj ((f.restrict h1).prodMap (f.restrict h2)) := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    show f ((z.1 : V) + (z.2 : V)) = f (z.1 : V) + f (z.2 : V)
    exact map_add f _ _
  conv_lhs => rw [q]
  rw [LinearMap.trace_conj', LinearMap.trace_prodMap']
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem trace_le (N : Submodule ℚ (ι → ℚ)) (f : N →ₗ[ℚ] N) (c : ℚ)
    (h : ∀ x : N, (x : ι → ℚ) ⬝ᵥ (f x : ι → ℚ) ≤ c * ((x : ι → ℚ) ⬝ᵥ (x : ι → ℚ))) :
    LinearMap.trace ℚ N f ≤ c * finrank ℚ N := by
  let B : LinearMap.BilinForm ℚ N := LinearMap.mk₂ ℚ (fun x y => (x : ι → ℚ) ⬝ᵥ (y : ι → ℚ))
    (fun a b d => by simp [add_dotProduct]) (fun r a b => by simp [smul_dotProduct])
    (fun a b d => by simp [dotProduct_add]) (fun r a b => by simp [dotProduct_smul])
  have Bs : LinearMap.IsSymm B := ⟨fun x y => dotProduct_comm _ _⟩
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis Bs
  rw [LinearMap.trace_eq_matrix_trace ℚ v, Matrix.trace]
  have each : ∀ i, (LinearMap.toMatrix v v f).diag i ≤ c := by
    intro i
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    have pos : 0 < (v i : ι → ℚ) ⬝ᵥ (v i : ι → ℚ) := by
      refine lt_of_le_of_ne (sum_nonneg fun j _ => mul_self_nonneg _) fun z => ?_
      exact v.ne_zero i (Subtype.ext (dotProduct_self_eq_zero.mp z.symm))
    have e : B (v i) (f (v i)) = v.repr (f (v i)) i * B (v i) (v i) := by
      conv_lhs => rw [← v.sum_repr (f (v i))]
      rw [map_sum, sum_eq_single i]
      · rw [map_smul, smul_eq_mul]
      · intro j _ ne
        have o : B (v i) (v j) = 0 := hv (Ne.symm ne)
        rw [map_smul, o, smul_zero]
      · exact fun n => absurd (mem_univ i) n
    have le := h (v i)
    have e' : (v i : ι → ℚ) ⬝ᵥ (f (v i) : ι → ℚ)
        = v.repr (f (v i)) i * ((v i : ι → ℚ) ⬝ᵥ (v i : ι → ℚ)) := e
    rw [e'] at le
    exact le_of_mul_le_mul_right le pos
  refine le_trans (sum_le_sum fun i _ => each i) ?_
  rw [sum_const, card_univ, ← finrank_eq_card_basis v, nsmul_eq_mul, mul_comm]
theorem charpoly_factors {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (f : V →ₗ[ℚ] V) (S : List ℚ[X]) (hS : ∀ q ∈ S, q.Monic ∧ Irreducible q)
    (h : aeval f S.prod = 0) : ∃ l : Multiset ℚ[X], (∀ q ∈ l, q ∈ S) ∧ f.charpoly = l.prod := by
  set b := finBasis ℚ V with hb
  set M := LinearMap.toMatrix b b f with hM
  have cp : M.charpoly = f.charpoly := LinearMap.charpoly_toMatrix f b
  have factor : ∀ q : ℚ[X], q.Monic → Irreducible q → q ∣ f.charpoly → q ∈ S := by
    intro q qm qi qd
    have : Fact (Irreducible q) := ⟨qi⟩
    set α := AdjoinRoot.root q with hα
    set φ := algebraMap ℚ (AdjoinRoot q) with hφ
    have root : (M.map φ).charpoly.eval α = 0 := by
      rw [charpoly_map, eval_map, cp]
      obtain ⟨r, hr⟩ := qd
      have z : q.eval₂ φ α = 0 := by
        rw [show φ = AdjoinRoot.of q from Subsingleton.elim _ _]
        exact AdjoinRoot.eval₂_root q
      rw [hr, eval₂_mul, z, zero_mul]
    rw [eval_charpoly] at root
    obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.mpr root
    have eig : M.map φ *ᵥ v = α • v := by
      rw [sub_mulVec, sub_eq_zero] at hv
      rw [← hv]
      funext i
      rw [scalar_apply, mulVec_diagonal]
      rfl
    have pw : ∀ p : ℚ[X], (aeval M p).map φ *ᵥ v = p.eval₂ φ α • v := by
      intro p
      induction p using Polynomial.induction_on with
      | C a =>
        rw [aeval_C, eval₂_C, Algebra.algebraMap_eq_smul_one]
        have : (a • (1 : Matrix (Fin (finrank ℚ V)) (Fin (finrank ℚ V)) ℚ)).map φ
            = φ a • 1 := by
          ext i j
          by_cases q : i = j <;> simp [q]
        rw [this, smul_mulVec, one_mulVec]
      | add p q a b =>
        rw [map_add, eval₂_add, add_smul, ← a, ← b, ← add_mulVec]
        congr 1
        ext i j
        simp [map_apply]
      | monomial n a ih =>
        have e : aeval M (C a * X ^ (n + 1)) = aeval M (C a * X ^ n) * M := by
          rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
        rw [e, Matrix.map_mul, ← mulVec_mulVec, eig, mulVec_smul, ih, smul_smul]
        congr 1
        simp only [eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X]
        ring
    have zero : aeval M S.prod = 0 := by
      have e := aeval_algHom_apply (LinearMap.toMatrixAlgEquiv b).toAlgHom f S.prod
      rw [h, map_zero] at e
      exact e
    have k := pw S.prod
    rw [zero] at k
    have k' : (0 : Matrix (Fin (finrank ℚ V)) (Fin (finrank ℚ V)) ℚ).map φ = 0 := by
      ext i j; simp
    rw [k', zero_mulVec] at k
    have ev : S.prod.eval₂ φ α = 0 := (smul_eq_zero.mp k.symm).resolve_right v0
    have dv : q ∣ S.prod := by
      rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, aeval_def]
      convert ev using 3
      exact Subsingleton.elim _ _
    obtain ⟨p, pS, qp⟩ := (qi.prime.dvd_prod_iff).mp dv
    have : q = p := eq_of_monic_of_associated qm (hS p pS).1
      (qi.associated_of_dvd (hS p pS).2 qp)
    exact this ▸ pS
  have ne : f.charpoly ≠ 0 := (LinearMap.charpoly_monic f).ne_zero
  refine ⟨UniqueFactorizationMonoid.normalizedFactors f.charpoly, fun q hq => ?_, ?_⟩
  · have i := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
    have m : q.Monic := by
      rw [← UniqueFactorizationMonoid.normalize_normalized_factor q hq]
      exact monic_normalize i.ne_zero
    exact factor q m i (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq)
  · rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq ne,
      (LinearMap.charpoly_monic f).normalize_eq_self]
theorem charpoly_trace {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (f : V →ₗ[ℚ] V) (l : Multiset ℚ[X]) (hl : ∀ q ∈ l, q.Monic) (h : f.charpoly = l.prod) :
    LinearMap.trace ℚ V f = -(l.map nextCoeff).sum ∧ finrank ℚ V = (l.map natDegree).sum := by
  set b := finBasis ℚ V with hb
  have deg : finrank ℚ V = (l.map natDegree).sum := by
    rw [← LinearMap.charpoly_natDegree f, h, natDegree_multiset_prod_of_monic l hl]
  refine ⟨?_, deg⟩
  have n : f.charpoly.nextCoeff = (l.map nextCoeff).sum := by
    rw [h]
    simpa using Monic.nextCoeff_multiset_prod l id hl
  rcases Nat.eq_zero_or_pos (finrank ℚ V) with z | pos
  · have : Subsingleton V := finrank_zero_iff.mp z
    have f0 : f = 0 := Subsingleton.elim _ _
    have c1 : f.charpoly.natDegree = 0 := by rw [LinearMap.charpoly_natDegree, z]
    rw [← n, nextCoeff, if_pos c1, f0, map_zero, neg_zero]
  · have : Nonempty (Fin (finrank ℚ V)) := ⟨⟨0, pos⟩⟩
    have t := trace_eq_neg_charpoly_coeff (LinearMap.toMatrix b b f)
    rw [LinearMap.charpoly_toMatrix, ← LinearMap.trace_eq_matrix_trace ℚ b] at t
    rw [t, ← n, nextCoeff, if_neg (by rw [LinearMap.charpoly_natDegree]; omega),
      LinearMap.charpoly_natDegree, Fintype.card_fin]
theorem trace_factors {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (f : V →ₗ[ℚ] V) (N : Submodule ℚ V) (hN : ∀ y ∈ N, f y ∈ N) (S : List ℚ[X])
    (hS : ∀ q ∈ S, q.Monic ∧ Irreducible q) (h : ∀ y ∈ N, aeval f S.prod y = 0) :
    ∃ l : Multiset ℚ[X], (∀ q ∈ l, q ∈ S)
      ∧ LinearMap.trace ℚ N (f.restrict hN) = -(l.map nextCoeff).sum
      ∧ finrank ℚ N = (l.map natDegree).sum := by
  have r : ∀ (g : ℚ[X]) (y : N), ((aeval (f.restrict hN) g) y : V) = aeval f g (y : V) := by
    intro g
    induction g using Polynomial.induction_on with
    | C a =>
      intro y
      rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      rfl
    | add g g' a b =>
      intro y
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ← a, ← b]
      rfl
    | monomial n a ih =>
      intro y
      rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval f), aeval_X, aeval_X,
        Module.End.mul_apply, Module.End.mul_apply, ih]
      rfl
  have z : aeval (f.restrict hN) S.prod = 0 := by
    refine LinearMap.ext fun y => Subtype.ext ?_
    rw [r]
    exact h y y.2
  obtain ⟨l, lm, lc⟩ := charpoly_factors (f.restrict hN) S hS z
  exact ⟨l, lm, charpoly_trace _ l (fun q hq => (hS q (lm q hq)).1) lc⟩
theorem cheb_zeta (d : ℕ) (h : 0 < d) (n : ℕ) :
    aeval (beta d) (Chebyshev.C ℚ n) = zeta d ^ n + (zeta d)⁻¹ ^ n := by
  have z0 : zeta d ≠ 0 := (zeta_prim d h).ne_zero h.ne'
  induction n using Nat.twoStepInduction with
  | zero => rw [Nat.cast_zero, Chebyshev.C_zero, map_ofNat, pow_zero, pow_zero]; norm_num
  | one => rw [Nat.cast_one, Chebyshev.C_one, aeval_X, pow_one, pow_one]; rfl
  | more n a b =>
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, Chebyshev.C_add_two, map_sub,
      map_mul, aeval_X, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, b, a]
    have i : zeta d * (zeta d)⁻¹ = 1 := mul_inv_cancel₀ z0
    unfold beta
    linear_combination (zeta d ^ n + (zeta d)⁻¹ ^ n) * i
theorem cheb_coprime (l : ℕ) (l28 : l ≤ 28) (l0 : 0 < l) (ne : l ≠ 18) :
    IsCoprime (psi 18) (Chebyshev.C ℚ l - 2) := by
  refine (psi_irred 18 (by norm_num) (by norm_num)).coprime_iff_not_dvd.mpr fun ⟨r, hr⟩ => ?_
  have p := zeta_prim 18 (by norm_num)
  have z0 : zeta 18 ≠ 0 := p.ne_zero (by norm_num)
  have e := congrArg (aeval (beta 18)) hr
  rw [map_mul, aeval_beta 18 (by norm_num) (by norm_num), zero_mul, map_sub, map_ofNat,
    cheb_zeta 18 (by norm_num), inv_pow, sub_eq_zero] at e
  have one : zeta 18 ^ l = 1 := by
    have n0 : zeta 18 ^ l ≠ 0 := pow_ne_zero _ z0
    have : (zeta 18 ^ l - 1) ^ 2 = 0 := by
      have i := mul_inv_cancel₀ n0
      linear_combination zeta 18 ^ l * e - i
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have d := p.dvd_of_pow_eq_one _ one
  obtain ⟨k, hk⟩ := d
  have : k = 1 := by
    rcases Nat.lt_trichotomy k 1 with h | h | h
    · interval_cases k; omega
    · exact h
    · omega
  omega
variable {β : Type*} [Fintype β] [DecidableEq β] {W : β → β → ℕ}
theorem ker18 (h : Two W) (N : Submodule ℚ (β → ℚ))
    (hN : ∀ y ∈ N, aeval (mat W) (psi 18) *ᵥ y = 0) : finrank ℚ N ≤ 6 := by
  classical
  have off : ∀ y ∈ N, ∀ u s, IsWalk W s → s 0 = u → ∀ l : ℕ, 0 < l → l ≤ 28 → l ≠ 18 →
      (∀ k, s (k + l) = s k) → y u = 0 := by
    intro y hy u s hs s0 l l0 l28 ne per
    have c : aeval (mat W) (Chebyshev.C ℚ l - 2) *ᵥ ev u = 0 := by
      have a : s l = u := by rw [← s0, ← zero_add (l : ℤ), per]
      have b : s (-l) = u := by rw [← s0, ← per (-l), neg_add_cancel]
      rw [map_sub, sub_mulVec, ← s0, cheb_walk h hs, a, b, s0, map_ofNat, ofNat_mulVec,
        two_smul, sub_self]
    obtain ⟨a, b, e⟩ := cheb_coprime l l28 l0 ne
    have k : ev u ⬝ᵥ y = 0 := by
      have q : y = aeval (mat W) (Chebyshev.C ℚ l - 2) *ᵥ (aeval (mat W) b *ᵥ y) := by
        rw [mulVec_mulVec, ← map_mul, show (Chebyshev.C ℚ l - 2) * b = 1 - a * psi 18 by
            linear_combination e, map_sub, map_one, map_mul, sub_mulVec, one_mulVec, ← mulVec_mulVec,
          hN y hy, mulVec_zero, sub_zero]
      rw [q, ← dot_swap h, c, zero_dotProduct]
    simpa [ev] using k
  by_cases ex : ∃ s, IsWalk W s ∧ (∀ k, s (k + 18) = s k) ∧
      Set.InjOn (fun i : ℕ => s i) (range 18)
  swap
  · have : N = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun y hy => funext fun u => ?_
      obtain ⟨s, hs, s0⟩ := walk_exists h u
      obtain ⟨l, l2, l28, per, inj⟩ := walk_period h hs
      refine off y hy u s hs s0 l (by omega) l28 (fun q => ?_) per
      subst q
      exact ex ⟨s, hs, by simpa using per, inj⟩
    rw [this, finrank_bot]
    omega
  obtain ⟨s, hs, per, inj⟩ := ex
  have recur : ∀ y ∈ N, ∀ k : ℤ, y (s (k + 3)) - y (s k) + y (s (k - 3)) = 0 := by
    intro y hy k
    have step : ∀ (v : β → ℚ) (j : ℤ), (mat W *ᵥ v) (s j) = v (s (j - 1)) + v (s (j + 1)) := by
      intro v j
      have a := mat_walk h hs (j - 1)
      rw [show j - 1 + 1 = j by ring, show j - 1 + 2 = j + 1 by ring] at a
      have b : (mat W *ᵥ v) (s j) = (mat W *ᵥ ev (s j)) ⬝ᵥ v := by
        have c := dot_swap h X (ev (s j)) v
        rw [aeval_X] at c
        rw [c]
        simp [ev]
      rw [b, a, add_dotProduct]
      simp [ev]
    have z := congrFun (hN y hy) (s k)
    have p : psi 18 = X ^ 3 - 3 * X - 1 := by
      simp [psi, psiL, ofL, map_ofNat]
      ring
    rw [p, map_sub, map_sub, map_pow, map_mul, map_ofNat, aeval_X, map_one, sub_mulVec,
      sub_mulVec, one_mulVec, ← mulVec_mulVec, ofNat_mulVec, pow_succ, pow_two,
      ← mulVec_mulVec, ← mulVec_mulVec] at z
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, step, smul_eq_mul] at z
    rw [show k - 1 - 1 - 1 = k - 3 by ring, show k - 1 - 1 + 1 = k - 1 by ring,
      show k - 1 + 1 - 1 = k - 1 by ring, show k - 1 + 1 + 1 = k + 1 by ring,
      show k + 1 - 1 - 1 = k - 1 by ring, show k + 1 - 1 + 1 = k + 1 by ring,
      show k + 1 + 1 - 1 = k + 1 by ring, show k + 1 + 1 + 1 = k + 3 by ring] at z
    linear_combination z
  have on : ∀ y ∈ N, (∀ i < 6, y (s (i : ℕ)) = 0) → y = 0 := by
    intro y hy zero
    have six : ∀ i : ℕ, i < 18 → y (s i) = 0 := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        rcases Nat.lt_or_ge i 6 with a | a
        · exact zero i a
        have r := recur y hy ((i : ℤ) - 3)
        rw [show (i : ℤ) - 3 + 3 = i by ring, show (i : ℤ) - 3 = ((i - 3 : ℕ) : ℤ) by omega,
          show ((i - 3 : ℕ) : ℤ) - 3 = ((i - 6 : ℕ) : ℤ) by omega,
          ih (i - 3) (by omega) (by omega), ih (i - 6) (by omega) (by omega)] at r
        linear_combination r
    have perZ : Function.Periodic s 18 := per
    have all : ∀ k : ℤ, y (s k) = 0 := by
      intro k
      have m0 : 0 ≤ k % 18 := Int.emod_nonneg _ (by norm_num)
      have m1 : k % 18 < 18 := Int.emod_lt_of_pos _ (by norm_num)
      have e : s k = s ((k % 18).toNat : ℕ) := by
        rw [Int.toNat_of_nonneg m0, Int.emod_def, mul_comm]
        exact (perZ.sub_int_mul_eq (k / 18)).symm
      rw [e]
      exact six _ (by omega)
    funext u
    obtain ⟨t, ht, t0⟩ := walk_exists h u
    obtain ⟨l, l2, l28, pert, injt⟩ := walk_period h ht
    by_cases q : l = 18
    swap
    · exact off y hy u t ht t0 l (by omega) l28 q pert
    subst q
    have meet : ∃ i j : ℕ, s i = t j := by
      by_contra c
      push Not at c
      have dj : Disjoint ((range 18).image fun i : ℕ => s i) ((range 18).image fun i : ℕ => t i) := by
        refine disjoint_left.mpr fun x a b => ?_
        obtain ⟨i, _, rfl⟩ := mem_image.mp a
        obtain ⟨j, _, e⟩ := mem_image.mp b
        exact c i j e.symm
      have card := card_le_univ (((range 18).image fun i : ℕ => s i)
        ∪ ((range 18).image fun i : ℕ => t i))
      rw [card_union_of_disjoint dj, card_image_of_injOn inj, card_image_of_injOn injt,
        card_range] at card
      have := h.small
      omega
    obtain ⟨i, j, e⟩ := meet
    have nb : t (j + 1) = s (i + 1) ∨ t (j + 1) = s (i - 1) := by
      have a := hs (i - 1) (t (j + 1))
      rw [show (i : ℤ) - 1 + 1 = i by ring, show (i : ℤ) - 1 + 2 = i + 1 by ring, e] at a
      have b := ht (j - 1) (t (j + 1))
      rw [show (j : ℤ) - 1 + 1 = j by ring, show (j : ℤ) - 1 + 2 = j + 1 by ring] at b
      rw [b] at a
      unfold ind at a
      rw [if_pos rfl] at a
      split_ifs at a with h1 h2 h3 <;> first
        | exact Or.inl (by assumption)
        | exact Or.inr (by assumption)
        | omega
    have range_t : ∃ k : ℤ, t 0 = s k := by
      rcases nb with q | q
      · have w := walk_unique (walk_shift ht j) (walk_shift hs i)
          (by simp only [zero_add]; exact e.symm) (by rw [add_comm 1, add_comm 1]; exact q)
        refine ⟨(i : ℤ) - j, ?_⟩
        have := w (-(j : ℤ))
        rwa [neg_add_cancel, show -(j : ℤ) + i = i - j by ring] at this
      · have w := walk_unique (walk_shift ht j) (walk_rev hs i)
          (by simp only [zero_add, sub_zero]; exact e.symm) (by rw [add_comm 1]; exact q)
        refine ⟨(i : ℤ) + j, ?_⟩
        have := w (-(j : ℤ))
        rwa [neg_add_cancel, show (i : ℤ) - -(j : ℤ) = i + j by ring] at this
    obtain ⟨k, hk⟩ := range_t
    rw [← t0, hk]
    exact all k
  let F : N →ₗ[ℚ] (Fin 6 → ℚ) := LinearMap.pi fun i =>
    (LinearMap.proj (s (i : ℕ))).comp N.subtype
  have inF : Function.Injective F := by
    refine (injective_iff_map_eq_zero F).mpr fun y hy => Subtype.ext ?_
    exact on y y.2 fun i hi => congrFun hy ⟨i, hi⟩
  have := LinearMap.finrank_le_finrank_of_injective inF
  simpa using this
theorem dot_one_mulVec {α γ : Type*} [Fintype α] [Fintype γ] (M : Matrix α γ ℚ) (x : γ → ℚ) :
    (fun _ => (1 : ℚ)) ⬝ᵥ (M *ᵥ x) = (Mᵀ *ᵥ fun _ => (1 : ℚ)) ⬝ᵥ x := by
  rw [dotProduct_mulVec, mulVec_transpose]
theorem const_mulVec {α γ : Type*} [Fintype γ] (x : γ → ℚ) (c : ℚ) (i : α) :
    ((of fun _ _ => c : Matrix α γ ℚ) *ᵥ x) i = c * ((fun _ => (1 : ℚ)) ⬝ᵥ x) := by
  simp [mulVec, dotProduct, mul_sum]
theorem finrank_cut {V V' : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup V'] [Module ℚ V'] (f : V →ₗ[ℚ] V') (U : Submodule ℚ V) :
    finrank ℚ U = finrank ℚ (U ⊓ LinearMap.ker f : Submodule ℚ V) + finrank ℚ (U.map f) := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.comp U.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp] at h
  have e : finrank ℚ (Submodule.comap U.subtype (LinearMap.ker f))
      = finrank ℚ (U ⊓ LinearMap.ker f : Submodule ℚ V) := by
    rw [← Submodule.map_comap_subtype]
    exact (Submodule.finrank_map_subtype_eq U _).symm
  omega
theorem trace_whole {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ] (M : Matrix γ γ ℚ)
    (lam : ℚ) (U : Submodule ℚ (γ → ℚ)) (hU : ∀ x ∈ U, M.mulVecLin x ∈ U)
    (M1 : (M *ᵥ fun _ => 1) = (fun _ => lam))
    (mem : ∀ x, x ∈ U ↔ (fun _ => (1 : ℚ)) ⬝ᵥ x = 0) :
    M.trace = LinearMap.trace ℚ U (M.mulVecLin.restrict hU) + lam
      ∧ finrank ℚ U + 1 = Fintype.card γ := by
  set one : γ → ℚ := fun _ => 1 with hone
  set S := Submodule.span ℚ {one} with hS
  have one0 : one ≠ 0 := fun h => by
    obtain ⟨i⟩ := ‹Nonempty γ›
    exact one_ne_zero (congrFun h i)
  have act : ∀ x ∈ S, M.mulVecLin x = lam • x := by
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, mulVecLin_apply, M1, smul_comm]
    congr 1
    funext i
    simp [hone]
  have hSi : ∀ x ∈ S, M.mulVecLin x ∈ S := fun x hx => by
    rw [act x hx]; exact S.smul_mem _ hx
  have pos : one ⬝ᵥ one ≠ 0 := fun h => one0 (dotProduct_self_eq_zero.mp h)
  have dj : Disjoint U S := by
    refine Submodule.disjoint_def.mpr fun x hx hx' => ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx'
    have := (mem _).mp hx
    rw [dotProduct_smul, smul_eq_mul] at this
    rw [(mul_eq_zero.mp this).resolve_right pos, zero_smul]
  have top : U ⊔ S = ⊤ := by
    refine eq_top_iff.mpr fun x _ => Submodule.mem_sup.mpr ?_
    set a := (one ⬝ᵥ x) / (one ⬝ᵥ one) with ha
    refine ⟨x - a • one, (mem _).mpr ?_, a • one, Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _), by abel⟩
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, ha, div_mul_cancel₀ _ pos, sub_self]
  have d1 : finrank ℚ S = 1 := finrank_span_singleton one0
  have tS : LinearMap.trace ℚ S (M.mulVecLin.restrict hSi) = lam := by
    have : M.mulVecLin.restrict hSi = lam • LinearMap.id := by
      refine LinearMap.ext fun x => Subtype.ext ?_
      exact act x x.2
    rw [this, map_smul, LinearMap.trace_id, d1, Nat.cast_one, smul_eq_mul, mul_one]
  have sp := trace_split M.mulVecLin ⊤ U S (fun _ _ => trivial) hU hSi dj top
  have full : LinearMap.trace ℚ (⊤ : Submodule ℚ (γ → ℚ))
      (M.mulVecLin.restrict fun _ _ => trivial) = M.trace := by
    have : M.mulVecLin.restrict (p := ⊤) (q := ⊤) (fun _ _ => trivial)
        = (Submodule.topEquiv (R := ℚ) (M := γ → ℚ)).symm.conj M.mulVecLin := by
      refine LinearMap.ext fun x => Subtype.ext ?_
      rfl
    rw [this, LinearMap.trace_conj', ← toLin'_apply', trace_toLin'_eq]
  refine ⟨by rw [← full, sp, tS], ?_⟩
  have := Submodule.finrank_sup_add_finrank_inf_eq U S
  rw [dj.eq_bot, finrank_bot, top, finrank_top, Module.finrank_fintype_fun_eq_card, d1] at this
  omega
set_option maxHeartbeats 2000000 in
theorem hand_alg {α : Type*} [Fintype α] [DecidableEq α] (P : Matrix α α ℚ) (Q : Matrix β β ℚ)
    (C : Matrix α β ℚ) (W1 : Matrix α α ℚ) (hW : Two W) (ca : Fintype.card α = 20)
    (cb : Fintype.card β = 28) (Ps : Pᵀ = P) (Qs : Qᵀ = Q) (W1s : W1ᵀ = W1)
    (W1n : ∀ u v, 0 ≤ W1 u v) (W1r : ∀ u, ∑ v, W1 u v = 4)
    (P1 : (P *ᵥ fun _ => 1) = fun _ => 17 / 2) (C1 : (C *ᵥ fun _ => 1) = fun _ => 14)
    (C1' : (Cᵀ *ᵥ fun _ => 1) = fun _ => 10) (Q1 : (Q *ᵥ fun _ => 1) = fun _ => 27 / 2)
    (trP : P.trace = 50) (trQ : Q.trace = 70)
    (e1 : P * P + C * Cᵀ = (of fun _ _ => 10) - W1 + (65 / 4 : ℚ) • 1)
    (e2 : P * C + C * Q = of fun _ _ => 11)
    (e3 : Cᵀ * C + Q * Q = (of fun _ _ => 11) - mat W + (65 / 4 : ℚ) • 1) : False := by
  let oa : α → ℚ := fun _ => 1
  let ob : β → ℚ := fun _ => 1
  let sa : (α → ℚ) →ₗ[ℚ] ℚ := dotProductBilin ℚ ℚ oa
  let sb : (β → ℚ) →ₗ[ℚ] ℚ := dotProductBilin ℚ ℚ ob
  let p := P.mulVecLin
  let q := Q.mulVecLin
  let c := C.mulVecLin
  let ct := Cᵀ.mulVecLin
  set Ua := LinearMap.ker sa with hUa
  set Ub := LinearMap.ker sb with hUb
  have ma : ∀ x : α → ℚ, x ∈ Ua ↔ oa ⬝ᵥ x = 0 := fun x => Iff.rfl
  have mb : ∀ x : β → ℚ, x ∈ Ub ↔ ob ⬝ᵥ x = 0 := fun x => Iff.rfl
  have sP : ∀ x, oa ⬝ᵥ (P *ᵥ x) = 17 / 2 * (oa ⬝ᵥ x) := fun x => by
    rw [dot_one_mulVec, Ps, P1]; simp [dotProduct, oa, mul_sum]
  have sQ : ∀ y, ob ⬝ᵥ (Q *ᵥ y) = 27 / 2 * (ob ⬝ᵥ y) := fun y => by
    rw [dot_one_mulVec, Qs, Q1]; simp [dotProduct, ob, mul_sum]
  have sC : ∀ y, oa ⬝ᵥ (C *ᵥ y) = 10 * (ob ⬝ᵥ y) := fun y => by
    rw [dot_one_mulVec, C1']; simp [dotProduct, ob, mul_sum]
  have sCt : ∀ x, ob ⬝ᵥ (Cᵀ *ᵥ x) = 14 * (oa ⬝ᵥ x) := fun x => by
    rw [dot_one_mulVec, transpose_transpose, C1]; simp [dotProduct, oa, mul_sum]
  have r2 : ∀ y ∈ Ub, P *ᵥ (C *ᵥ y) = -(C *ᵥ (Q *ᵥ y)) := by
    intro y hy
    have h := congrArg (fun M : Matrix α β ℚ => M *ᵥ y) e2
    simp only [add_mulVec, ← mulVec_mulVec] at h
    refine eq_neg_of_add_eq_zero_left (h.trans (funext fun i => ?_))
    rw [const_mulVec, (mb y).mp hy, mul_zero]
    rfl
  have r2t : ∀ x ∈ Ua, Q *ᵥ (Cᵀ *ᵥ x) = -(Cᵀ *ᵥ (P *ᵥ x)) := by
    intro x hx
    have t : Cᵀ * P + Q * Cᵀ = of fun _ _ => 11 := by
      have h := congrArg Matrix.transpose e2
      rw [transpose_add, transpose_mul, transpose_mul, Ps, Qs] at h
      exact h
    have h := congrArg (fun M : Matrix β α ℚ => M *ᵥ x) t
    simp only [add_mulVec, ← mulVec_mulVec] at h
    refine eq_neg_of_add_eq_zero_right (h.trans (funext fun i => ?_))
    rw [const_mulVec, (ma x).mp hx, mul_zero]
    rfl
  set K := Ub ⊓ LinearMap.ker c with hK
  set K' := Ua.map ct with hK'
  set L := Ua ⊓ LinearMap.ker ct with hL
  set L' := Ub.map c with hL'
  have K'U : K' ≤ Ub := by
    rintro y ⟨x, hx, rfl⟩
    show ob ⬝ᵥ (Cᵀ *ᵥ x) = 0
    rw [sCt, (ma x).mp hx, mul_zero]
  have L'U : L' ≤ Ua := by
    rintro x ⟨y, hy, rfl⟩
    show oa ⬝ᵥ (C *ᵥ y) = 0
    rw [sC, (mb y).mp hy, mul_zero]
  have pU : ∀ x ∈ Ua, p x ∈ Ua := fun x hx => by
    show oa ⬝ᵥ (P *ᵥ x) = 0
    rw [sP, (ma x).mp hx, mul_zero]
  have qU : ∀ y ∈ Ub, q y ∈ Ub := fun y hy => by
    show ob ⬝ᵥ (Q *ᵥ y) = 0
    rw [sQ, (mb y).mp hy, mul_zero]
  have qK : ∀ y ∈ K, q y ∈ K := by
    rintro y ⟨hy, cy⟩
    have cy' : C *ᵥ y = 0 := cy
    refine ⟨qU y hy, ?_⟩
    show C *ᵥ (Q *ᵥ y) = 0
    rw [← neg_eq_zero, ← r2 y hy, cy', mulVec_zero]
  have qK' : ∀ y ∈ K', q y ∈ K' := by
    rintro y ⟨x, hx, rfl⟩
    refine ⟨-(p x), Ua.neg_mem (pU x hx), ?_⟩
    show Cᵀ *ᵥ (-(P *ᵥ x)) = Q *ᵥ (Cᵀ *ᵥ x)
    rw [mulVec_neg, r2t x hx]
  have pL : ∀ x ∈ L, p x ∈ L := by
    rintro x ⟨hx, cx⟩
    have cx' : Cᵀ *ᵥ x = 0 := cx
    refine ⟨pU x hx, ?_⟩
    show Cᵀ *ᵥ (P *ᵥ x) = 0
    rw [← neg_eq_zero, ← r2t x hx, cx', mulVec_zero]
  have pL' : ∀ x ∈ L', p x ∈ L' := by
    rintro x ⟨y, hy, rfl⟩
    refine ⟨-(q y), Ub.neg_mem (qU y hy), ?_⟩
    show C *ᵥ (-(Q *ᵥ y)) = P *ᵥ (C *ᵥ y)
    rw [mulVec_neg, r2 y hy]
  have adj : ∀ (x : α → ℚ) (y : β → ℚ), (Cᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (C *ᵥ y) := fun x y => by
    rw [mulVec_transpose, dotProduct_mulVec]
  have djK : Disjoint K K' := by
    refine Submodule.disjoint_def.mpr fun y hy hy' => dotProduct_self_eq_zero.mp ?_
    obtain ⟨x, _, rfl⟩ := hy'
    have cy : C *ᵥ (Cᵀ *ᵥ x) = 0 := hy.2
    show (Cᵀ *ᵥ x) ⬝ᵥ (Cᵀ *ᵥ x) = 0
    rw [adj, cy, dotProduct_zero]
  have djL : Disjoint L L' := by
    refine Submodule.disjoint_def.mpr fun x hx hx' => dotProduct_self_eq_zero.mp ?_
    obtain ⟨y, _, rfl⟩ := hx'
    have cx : Cᵀ *ᵥ (C *ᵥ y) = 0 := hx.2
    show (C *ᵥ y) ⬝ᵥ (C *ᵥ y) = 0
    rw [← adj, cx, zero_dotProduct]
  have rb : finrank ℚ Ub = finrank ℚ K + finrank ℚ L' := finrank_cut c Ub
  have ra : finrank ℚ Ua = finrank ℚ L + finrank ℚ K' := finrank_cut ct Ua
  have leb : finrank ℚ K + finrank ℚ K' ≤ finrank ℚ Ub := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq, djK.eq_bot, finrank_bot, Nat.add_zero]
    exact Submodule.finrank_mono (sup_le inf_le_left K'U)
  have lea : finrank ℚ L + finrank ℚ L' ≤ finrank ℚ Ua := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq, djL.eq_bot, finrank_bot, Nat.add_zero]
    exact Submodule.finrank_mono (sup_le inf_le_left L'U)
  have same : finrank ℚ K' = finrank ℚ L' := by omega
  have supK : K ⊔ K' = Ub := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left K'U) ?_
    have := Submodule.finrank_sup_add_finrank_inf_eq K K'
    rw [djK.eq_bot, finrank_bot, Nat.add_zero] at this
    omega
  have supL : L ⊔ L' = Ua := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left L'U) ?_
    have := Submodule.finrank_sup_add_finrank_inf_eq L L'
    rw [djL.eq_bot, finrank_bot, Nat.add_zero] at this
    omega
  have cancel : LinearMap.trace ℚ K' (q.restrict qK')
      = -LinearMap.trace ℚ L' (p.restrict pL') := by
    have cm : ∀ y ∈ K', c y ∈ L' := fun y hy => ⟨y, K'U hy, rfl⟩
    let g := c.restrict cm
    have inj : Function.Injective g := by
      refine (injective_iff_map_eq_zero g).mpr fun y hy => Subtype.ext ?_
      have cy : c y = 0 := congrArg Subtype.val hy
      exact Submodule.disjoint_def.mp djK _ ⟨K'U y.2, cy⟩ y.2
    have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := g) same).mp inj
    let e := LinearEquiv.ofBijective g ⟨inj, sur⟩
    have con : p.restrict pL' = e.conj (-(q.restrict qK')) := by
      refine LinearMap.ext fun x => ?_
      obtain ⟨z, rfl⟩ := e.surjective x
      rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
      refine Subtype.ext ?_
      show P *ᵥ (C *ᵥ (z : β → ℚ)) = C *ᵥ (-(Q *ᵥ (z : β → ℚ)))
      rw [r2 _ (K'U z.2), mulVec_neg]
    rw [con, LinearMap.trace_conj']
    have t := map_neg (LinearMap.trace ℚ K') (q.restrict qK')
    linarith [t]
  have splitK := trace_split q Ub K K' qU qK qK' djK supK
  have splitL := trace_split p Ua L L' pU pL pL' djL supL
  have na : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have nb : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨tP, dUa⟩ := trace_whole P (17 / 2) Ua pU P1 ma
  obtain ⟨tQ, _⟩ := trace_whole Q (27 / 2) Ub qU Q1 mb
  have total : LinearMap.trace ℚ L (p.restrict pL) + LinearMap.trace ℚ K (q.restrict qK) = 98 := by
    have a : (17 / 2 : ℚ) + LinearMap.trace ℚ Ua (p.restrict pU) = 50 := by
      rw [← trP, tP, add_comm]
    have b : (27 / 2 : ℚ) + LinearMap.trace ℚ Ub (q.restrict qU) = 70 := by
      rw [← trQ, tQ, add_comm]
    linear_combination a + b - splitL - splitK - cancel
  have boundL : LinearMap.trace ℚ L (p.restrict pL) ≤ 9 / 2 * 19 := by
    refine le_trans (trace_le L _ (9 / 2) fun x => ?_) ?_
    swap
    · have : finrank ℚ L ≤ 19 := by
        have := Submodule.finrank_mono (show L ≤ Ua from inf_le_left)
        omega
      have : (finrank ℚ L : ℚ) ≤ 19 := by exact_mod_cast this
      linarith
    obtain ⟨x, hx, cx⟩ := x
    change x ⬝ᵥ (P *ᵥ x) ≤ 9 / 2 * (x ⬝ᵥ x)
    have cx' : Cᵀ *ᵥ x = 0 := cx
    have sq : (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = 65 / 4 * (x ⬝ᵥ x) - x ⬝ᵥ (W1 *ᵥ x) := by
      have h := congrArg (fun M : Matrix α α ℚ => x ⬝ᵥ (M *ᵥ x)) e1
      simp only [add_mulVec, sub_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec, cx',
        mulVec_zero, add_zero, dotProduct_add, dotProduct_sub, dotProduct_smul] at h
      have j : x ⬝ᵥ ((of fun _ _ => (10 : ℚ)) *ᵥ x) = 0 := by
        refine sum_eq_zero fun i _ => ?_
        rw [const_mulVec, (ma x).mp hx, mul_zero, mul_zero]
      have s : x ⬝ᵥ (P *ᵥ (P *ᵥ x)) = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, Ps]
      rw [j, s, smul_eq_mul] at h
      rw [h]; ring
    have low : -(4 * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (W1 *ᵥ x) := by
      have sym : ∀ u v, W1 u v = W1 v u := fun u v => congrFun (congrFun W1s v) u
      have a : ∑ u, ∑ v, W1 u v * x u ^ 2 = 4 * (x ⬝ᵥ x) := by
        simp only [← sum_mul, W1r, dotProduct, mul_sum, pow_two]
      have b : ∑ u, ∑ v, W1 u v * x v ^ 2 = 4 * (x ⬝ᵥ x) := by
        rw [sum_comm, ← a]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [sym]
      have d : x ⬝ᵥ (W1 *ᵥ x) = ∑ u, ∑ v, W1 u v * (x u * x v) := by
        simp only [dotProduct, mulVec, mul_sum]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
      have n : 0 ≤ ∑ u, ∑ v, W1 u v * (x u + x v) ^ 2 :=
        sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (W1n u v) (sq_nonneg _)
      have e : ∑ u, ∑ v, W1 u v * (x u + x v) ^ 2
          = ∑ u, ∑ v, W1 u v * x u ^ 2 + ∑ u, ∑ v, W1 u v * x v ^ 2
            + 2 * ∑ u, ∑ v, W1 u v * (x u * x v) := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
      rw [e, a, b, ← d] at n
      linarith
    have z : 0 ≤ ((9 / 2 : ℚ) • x - P *ᵥ x) ⬝ᵥ ((9 / 2 : ℚ) • x - P *ᵥ x) :=
      sum_nonneg fun i _ => mul_self_nonneg _
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul] at z
    rw [dotProduct_comm (P *ᵥ x) x, sq] at z
    linarith
  have boundK : LinearMap.trace ℚ K (q.restrict qK) ≤ 9 := by
    let w := (mat W).mulVecLin
    have sqQ : ∀ y ∈ K, mat W *ᵥ y = (65 / 4 : ℚ) • y - Q *ᵥ (Q *ᵥ y) := by
      rintro y ⟨hy, cy⟩
      have cy' : C *ᵥ y = 0 := cy
      have h := congrArg (fun M : Matrix β β ℚ => M *ᵥ y) e3
      simp only [add_mulVec, sub_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec, cy',
        mulVec_zero, zero_add] at h
      have j : (of fun _ _ => (11 : ℚ) : Matrix β β ℚ) *ᵥ y = 0 := by
        funext i
        rw [const_mulVec, (mb y).mp hy, mul_zero]
        rfl
      rw [j, zero_sub] at h
      rw [h]
      abel
    have wK : ∀ y ∈ K, w y ∈ K := fun y hy => by
      show mat W *ᵥ y ∈ K
      rw [sqQ y hy]
      exact K.sub_mem (K.smul_mem _ hy) (qK _ (qK _ hy))
    set X2 : K →ₗ[ℚ] K := (2 : ℚ) • q.restrict qK with hX2
    set T := w.restrict wK with hT
    obtain ⟨s, hs⟩ : ∃ s : ℚ[X], s = Polynomial.C (65 / 4) - Polynomial.C (1 / 4) * Polynomial.X ^ 2 :=
      ⟨_, rfl⟩
    have Ts : aeval X2 s = T := by
      refine LinearMap.ext fun y => Subtype.ext ?_
      rw [hs, map_sub, map_mul, aeval_C, aeval_C, map_pow, aeval_X, LinearMap.sub_apply,
        Module.End.mul_apply, pow_two, Module.End.mul_apply]
      show (65 / 4 : ℚ) • (y : β → ℚ) - (1 / 4 : ℚ) • ((2 : ℚ) • (Q *ᵥ ((2 : ℚ) • (Q *ᵥ (y : β → ℚ)))))
        = mat W *ᵥ (y : β → ℚ)
      rw [sqQ y y.2, mulVec_smul, smul_smul, smul_smul]
      norm_num
    have res : ∀ (f : ℚ[X]) (y : K), ((aeval T f) y : β → ℚ) = aeval (mat W) f *ᵥ (y : β → ℚ) := by
      intro f
      induction f using Polynomial.induction_on with
      | C a =>
        intro y
        rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          LinearMap.smul_apply, smul_mulVec, one_mulVec]
        rfl
      | add f g a b =>
        intro y
        rw [map_add, map_add, LinearMap.add_apply, add_mulVec, ← a, ← b]
        rfl
      | monomial n a ih =>
        intro y
        rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval (mat W)), aeval_X, aeval_X,
          Module.End.mul_apply, ← mulVec_mulVec, ih]
        rfl
    have viaX : ∀ f : ℚ[X], aeval X2 (f.comp s) = aeval T f := fun f => by
      rw [aeval_comp, Ts]
    obtain ⟨D, hD⟩ : ∃ D : List ℕ,
        D = divs' 28 ++ (List.range 29).filter fun d => decide (d ≠ 0 ∧ ¬ d ∣ 28) := ⟨_, rfl⟩
    have Dmem : ∀ d ∈ D, d < 29 ∧ 0 < d := by
      intro d hd
      have all : ∀ d ∈ D, d < 29 ∧ 0 < d := by rw [hD]; decide
      exact all d hd
    have m18 : 18 ∈ D := by rw [hD]; exact mem_Psi 18 (by norm_num) (by norm_num)
    have gg_eq : ∀ d, gg d = Polynomial.C ((-4) ^ psiDeg d) * (psi d).comp s := fun d => by
      rw [hs]; rfl
    have prodG : aeval X2 (D.map gg).prod = 0 := by
      have e : (D.map gg).prod
          = (D.map fun d => Polynomial.C ((-4 : ℚ) ^ psiDeg d)).prod * (D.map psi).prod.comp s := by
        have g : ∀ l : List ℕ, (l.map gg).prod
            = (l.map fun d => Polynomial.C ((-4 : ℚ) ^ psiDeg d)).prod * (l.map psi).prod.comp s := by
          intro l
          induction l with
          | nil => simp
          | cons a l ih =>
            simp only [List.map_cons, List.prod_cons, mul_comp, ih, gg_eq]
            ring
        exact g D
      have z : aeval T Psi = 0 := by
        refine LinearMap.ext fun y => Subtype.ext ?_
        rw [res, Psi_kills hW, zero_mulVec]
        rfl
      rw [e, map_mul, viaX, show (D.map psi).prod = Psi by rw [hD]; rfl, z, mul_zero]
    obtain ⟨h1, hh1⟩ : ∃ f : ℚ[X],
        f = Polynomial.X ^ 3 - 9 * Polynomial.X ^ 2 - 57 * Polynomial.X + 521 := ⟨_, rfl⟩
    obtain ⟨h2, hh2⟩ : ∃ f : ℚ[X],
        f = Polynomial.X ^ 3 + 9 * Polynomial.X ^ 2 - 57 * Polynomial.X - 521 := ⟨_, rfl⟩
    have g18 : gg 18 = h1 * h2 := by
      have p : psi 18 = Polynomial.X ^ 3 - 3 * Polynomial.X - 1 := by
        simp [psi, psiL, ofL, map_ofNat]
        ring
      have d3 : psiDeg 18 = 3 := rfl
      rw [gg_eq, d3, p, hh1, hh2, hs]
      refine Polynomial.funext fun t => ?_
      simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_add, eval_pow, eval_X, eval_one,
        eval_ofNat]
      ring
    have cubic : ∀ a b c : ℤ, (a = -9 ∧ b = -57 ∧ c = 521) ∨ (a = 9 ∧ b = -57 ∧ c = -521) →
        ∀ f : ℚ[X], f = Polynomial.X ^ 3 + Polynomial.C (a : ℚ) * Polynomial.X ^ 2
          + Polynomial.C (b : ℚ) * Polynomial.X + Polynomial.C (c : ℚ) →
        f.Monic ∧ f.natDegree = 3 ∧ f.nextCoeff = a ∧ Irreducible f := by
      intro a b cc hab f hf
      have m : f.Monic := by rw [hf]; monicity!
      have d : f.natDegree = 3 := by rw [hf]; compute_degree!
      have n : f.nextCoeff = a := by
        rw [nextCoeff_of_natDegree_pos (by omega), d, hf]
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
        norm_num
      refine ⟨m, d, n, ?_⟩
      rw [m.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
      refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
      have root := (mem_roots m.ne_zero).mp hr
      have mz : (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X
          + Polynomial.C cc : ℤ[X]).Monic := by monicity!
      have fz : aeval r (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X ^ 2
          + Polynomial.C b * Polynomial.X + Polynomial.C cc : ℤ[X]) = 0 := by
        rw [IsRoot, hf] at root
        simpa using root
      obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp ⟨_, mz, fz⟩
      have zz : z ^ 3 + a * z ^ 2 + b * z + cc = 0 := by
        rw [← hz] at fz
        have : ((z ^ 3 + a * z ^ 2 + b * z + cc : ℤ) : ℚ) = 0 := by
          simpa using fz
        exact_mod_cast this
      have dv : z ∣ cc := ⟨-(z ^ 2 + a * z + b), by linear_combination zz⟩
      have bd : z.natAbs ∣ 521 := by
        have c5 : cc.natAbs = 521 := by omega
        rw [← c5]
        exact Int.natAbs_dvd_natAbs.mpr dv
      have pr : Nat.Prime 521 := by norm_num
      rcases (Nat.dvd_prime pr).mp bd with q | q <;>
        rcases Int.natAbs_eq z with e | e <;> rw [q] at e <;>
        rcases hab with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> rw [e, ha, hb, hc] at zz <;>
        norm_num at zz
    obtain ⟨m1, d1, n1, i1⟩ := cubic (-9) (-57) 521 (Or.inl ⟨rfl, rfl, rfl⟩) h1 (by
      rw [hh1]; push_cast [map_neg, map_ofNat]; ring)
    obtain ⟨m2, d2, n2, i2⟩ := cubic 9 (-57) (-521) (Or.inr ⟨rfl, rfl, rfl⟩) h2 (by
      rw [hh2]; push_cast [map_neg, map_ofNat]; ring)
    have gn : ∀ d ∈ D, d ≠ 18 → (gg d).Monic ∧ Irreducible (gg d) ∧ (gg d).nextCoeff = 0 := by
      intro d hd ne
      obtain ⟨d29, d0⟩ := Dmem d hd
      obtain ⟨gm, gd⟩ := gg_monic d d29 d0
      refine ⟨gm, gg_irred d d29 d0 ne, ?_⟩
      have pos : 0 < psiDeg d := by
        have all : ∀ d < 29, 0 < d → 0 < psiDeg d := by decide
        exact all d d29 d0
      have even : (gg d).comp (-Polynomial.X) = gg d := by
        rw [gg_eq, mul_comp, C_comp, comp_assoc, hs]
        simp
      rw [nextCoeff_of_natDegree_pos (by omega)]
      have c := congrArg (fun f : ℚ[X] => f.coeff ((gg d).natDegree - 1)) even
      have odd : Odd ((gg d).natDegree - 1) := ⟨psiDeg d - 1, by omega⟩
      have neg : (-Polynomial.X : ℚ[X]) = Polynomial.C (-1) * Polynomial.X := by simp
      simp only [neg, comp_C_mul_X_coeff, odd.neg_one_pow] at c
      linarith
    obtain ⟨R, hR⟩ : ∃ R : ℚ[X], R = ((D.erase 18).map gg).prod := ⟨_, rfl⟩
    have perm : (D.map gg).prod = h1 * (h2 * R) := by
      rw [((List.perm_cons_erase m18).map gg).prod_eq, List.map_cons, List.prod_cons, g18, hR,
        mul_assoc]
    have nd : D.Nodup := by rw [hD]; exact Psi_nodup
    have S2 : ∀ f ∈ h2 :: (D.erase 18).map gg, f.Monic ∧ Irreducible f
        ∧ (f.nextCoeff = 9 ∨ f.nextCoeff = 0) := by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨m2, i2, Or.inl (by rw [n2]; norm_num)⟩
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hf
        obtain ⟨ne, hd⟩ := (List.Nodup.mem_erase_iff nd).mp hd
        obtain ⟨a, b, c⟩ := gn d hd ne
        exact ⟨a, b, Or.inr c⟩
    have cop : IsCoprime h1 (h2 * R) := by
      refine i1.coprime_iff_not_dvd.mpr fun dv => ?_
      have : h1 ∈ h2 :: (D.erase 18).map gg := by
        have dv' : h1 ∣ (h2 :: (D.erase 18).map gg).prod := by rw [List.prod_cons, ← hR]; exact dv
        obtain ⟨f, hf, q⟩ := i1.prime.dvd_prod_iff.mp dv'
        have : h1 = f := eq_of_monic_of_associated m1 (S2 f hf).1
          (i1.associated_of_dvd (S2 f hf).2.1 q)
        exact this ▸ hf
      have nc := (S2 _ this).2.2
      rw [n1] at nc
      norm_num at nc
    have all0 : aeval X2 (h1 * (h2 * R)) = 0 := by rw [← perm]; exact prodG
    obtain ⟨M1, hM1⟩ : ∃ M : Submodule ℚ K, M = LinearMap.ker (aeval X2 h1) := ⟨_, rfl⟩
    obtain ⟨M2, hM2⟩ : ∃ M : Submodule ℚ K, M = LinearMap.ker (aeval X2 (h2 * R)) := ⟨_, rfl⟩
    have inv : ∀ f : ℚ[X], ∀ y ∈ LinearMap.ker (aeval X2 f), X2 y ∈ LinearMap.ker (aeval X2 f) := by
      intro f y hy
      have c : aeval X2 f * X2 = X2 * aeval X2 f := by
        conv_lhs => arg 2; rw [← aeval_X (R := ℚ) X2]
        conv_rhs => arg 1; rw [← aeval_X (R := ℚ) X2]
        rw [← map_mul, ← map_mul, mul_comm]
      have := congrArg (fun g : K →ₗ[ℚ] K => g y) c
      simp only [Module.End.mul_apply] at this
      rw [LinearMap.mem_ker] at hy ⊢
      rw [this, hy, map_zero]
    have dj : Disjoint M1 M2 := by
      rw [hM1, hM2]; exact Polynomial.disjoint_ker_aeval_of_isCoprime X2 cop
    have sup : M1 ⊔ M2 = ⊤ := by
      rw [hM1, hM2, Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime X2 cop, all0,
        LinearMap.ker_zero]
    have i1' : ∀ y ∈ M1, X2 y ∈ M1 := by rw [hM1]; exact inv h1
    have i2' : ∀ y ∈ M2, X2 y ∈ M2 := by rw [hM2]; exact inv (h2 * R)
    have sp := trace_compl X2 M1 M2 i1' i2' ⟨dj, codisjoint_iff.mpr sup⟩
    have k1 : LinearMap.trace ℚ M1 (X2.restrict i1') ≤ 18 := by
      obtain ⟨l, lm, tr, dm⟩ := trace_factors X2 M1 i1' [h1]
        (fun f hf => by rw [List.mem_singleton] at hf; exact hf ▸ ⟨m1, i1⟩)
        (fun y hy => by rw [List.prod_singleton]; rw [hM1] at hy; exact hy)
      have lr : l = Multiset.replicate l.card h1 :=
        Multiset.eq_replicate_card.mpr fun f hf => List.mem_singleton.mp (lm f hf)
      have small : finrank ℚ M1 ≤ 6 := by
        have le := ker18 hW (M1.map K.subtype) (by
          rintro _ ⟨y, hy, rfl⟩
          have a : aeval X2 h1 y = 0 := by rw [hM1] at hy; exact hy
          have b : aeval X2 (gg 18) y = 0 := by
            rw [g18, mul_comm, map_mul, Module.End.mul_apply, a, map_zero]
          rw [gg_eq, map_mul, Module.End.mul_apply, viaX, aeval_C,
            Module.algebraMap_end_apply] at b
          have c := (smul_eq_zero.mp b).resolve_left (pow_ne_zero _ (by norm_num))
          have d := res (psi 18) y
          rw [c] at d
          exact d.symm)
        rwa [Submodule.finrank_map_subtype_eq] at le
      rw [lr, Multiset.map_replicate, Multiset.sum_replicate] at tr dm
      rw [d1, smul_eq_mul] at dm
      rw [tr, n1, nsmul_eq_mul]
      have : (l.card : ℚ) ≤ 2 := by exact_mod_cast (show l.card ≤ 2 by omega)
      push_cast
      linarith
    have k2 : LinearMap.trace ℚ M2 (X2.restrict i2') ≤ 0 := by
      obtain ⟨l, lm, tr, -⟩ := trace_factors X2 M2 i2' (h2 :: (D.erase 18).map gg)
        (fun f hf => ⟨(S2 f hf).1, (S2 f hf).2.1⟩)
        (fun y hy => by rw [List.prod_cons, ← hR]; rw [hM2] at hy; exact hy)
      rw [tr, neg_nonpos]
      refine Multiset.sum_nonneg fun x hx => ?_
      obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.mp hx
      rcases (S2 f (lm f hf)).2.2 with q | q <;> rw [q]
      norm_num
    have X18 : LinearMap.trace ℚ K X2 ≤ 18 := by
      rw [sp]
      linarith
    rw [hX2, map_smul, smul_eq_mul] at X18
    linarith
  linarith
end LeapsInBounds.Proofs.BookRamsey717
