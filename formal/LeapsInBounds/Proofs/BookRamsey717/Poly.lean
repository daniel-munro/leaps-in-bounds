module
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
@[expose] public section
open Polynomial
namespace LeapsInBounds.Proofs.BookRamsey717
noncomputable def ofL (l : List ℤ) : ℚ[X] := l.foldr (fun a p => C (a : ℚ) + X * p) 0
def ladd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: ladd p q
def lmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => ladd (q.map (a * ·)) (0 :: lmul p q)
theorem ofL_cons (a : ℤ) (l : List ℤ) : ofL (a :: l) = C (a : ℚ) + X * ofL l := rfl
theorem ofL_ladd (p q : List ℤ) : ofL (ladd p q) = ofL p + ofL q := by
  induction p generalizing q with
  | nil => simp [ladd, ofL]
  | cons a p ih =>
    cases q with
    | nil => simp [ladd, ofL]
    | cons b q =>
      rw [ladd, ofL_cons, ofL_cons, ofL_cons, ih]
      push_cast [map_add]
      ring
theorem ofL_smul (a : ℤ) (q : List ℤ) : ofL (q.map (a * ·)) = C (a : ℚ) * ofL q := by
  induction q with
  | nil => simp [ofL]
  | cons b q ih =>
    rw [List.map_cons, ofL_cons, ofL_cons, ih]
    push_cast [map_mul]
    ring
theorem ofL_lmul (p q : List ℤ) : ofL (lmul p q) = ofL p * ofL q := by
  induction p with
  | nil => simp [lmul, ofL]
  | cons a p ih =>
    rw [lmul, ofL_ladd, ofL_smul, ofL_cons, ofL_cons, ih]
    simp only [Int.cast_zero, map_zero, zero_add]
    ring
def lpal (f : List ℤ) : List ℤ :=
  ((f.foldr (fun a r => (ladd (lmul r.1 [1, 0, 1]) (List.replicate r.2 0 ++ [a]), r.2 + 1))
    (([] : List ℤ), 0))).1
theorem aeval_lpal (z : ℂ) (hz : z ≠ 0) (f : List ℤ) (hf : f ≠ []) :
    aeval z (ofL (lpal f)) = z ^ (f.length - 1) * aeval (z + z⁻¹) (ofL f) := by
  have key : ∀ f : List ℤ,
      (f.foldr (fun a r => (ladd (lmul r.1 [1, 0, 1]) (List.replicate r.2 0 ++ [a]), r.2 + 1))
        (([] : List ℤ), 0)).2 = f.length
      ∧ z * aeval z (ofL (lpal f)) = z ^ f.length * aeval (z + z⁻¹) (ofL f) := by
    have rep : ∀ (n : ℕ) (a : ℤ), aeval z (ofL (List.replicate n 0 ++ [a])) = z ^ n * a := by
      intro n a
      induction n with
      | zero => simp [ofL]
      | succ n ih =>
        rw [List.replicate_succ, List.cons_append, ofL_cons, map_add, map_mul, ih]
        simp [pow_succ']
        ring
    intro f
    induction f with
    | nil => simp [lpal, ofL]
    | cons a f ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨by rw [List.foldr_cons, List.length_cons, ← h1], ?_⟩
      have e : lpal (a :: f) = ladd (lmul (lpal f) [1, 0, 1])
          (List.replicate f.length 0 ++ [a]) := by
        unfold lpal
        rw [List.foldr_cons]
        dsimp only
        rw [h1]
      have q : aeval z (ofL [1, 0, 1]) = z * (z + z⁻¹) := by
        simp [ofL]
        field_simp
        ring
      rw [e, ofL_ladd, ofL_lmul, map_add, map_mul, q, rep, ofL_cons, map_add, map_mul,
        aeval_X, aeval_C, List.length_cons, pow_succ]
      simp only [eq_intCast, map_intCast]
      linear_combination (z * (z + z⁻¹)) * h2
  have h := (key f).2
  obtain ⟨n, hn⟩ : ∃ n, f.length = n + 1 :=
    ⟨f.length - 1, by have := List.length_pos_of_ne_nil hf; omega⟩
  rw [hn, pow_succ'] at h
  rw [hn, Nat.add_sub_cancel]
  exact mul_left_cancel₀ hz (by rw [h]; ring)
def psiL : ℕ → List ℤ
  | 1 => [-2, 1]
  | 2 => [2, 1]
  | 3 => [1, 1]
  | 4 => [0, 1]
  | 5 => [-1, 1, 1]
  | 6 => [-1, 1]
  | 7 => [-1, -2, 1, 1]
  | 8 => [-2, 0, 1]
  | 9 => [1, -3, 0, 1]
  | 10 => [-1, -1, 1]
  | 11 => [1, 3, -3, -4, 1, 1]
  | 12 => [-3, 0, 1]
  | 13 => [-1, 3, 6, -4, -5, 1, 1]
  | 14 => [1, -2, -1, 1]
  | 15 => [1, 4, -4, -1, 1]
  | 16 => [2, 0, -4, 0, 1]
  | 17 => [1, -4, -10, 10, 15, -6, -7, 1, 1]
  | 18 => [-1, -3, 0, 1]
  | 19 => [1, 5, -10, -20, 15, 21, -7, -8, 1, 1]
  | 20 => [5, 0, -5, 0, 1]
  | 21 => [1, -8, 8, 6, -6, -1, 1]
  | 22 => [-1, 3, 3, -4, -1, 1]
  | 23 => [-1, -6, 15, 35, -35, -56, 28, 36, -9, -10, 1, 1]
  | 24 => [1, 0, -4, 0, 1]
  | 25 => [-1, 5, 25, -5, -50, 1, 35, 0, -10, 0, 1]
  | 26 => [-1, -3, 6, 4, -5, -1, 1]
  | 27 => [1, 9, 0, -30, 0, 27, 0, -9, 0, 1]
  | 28 => [-7, 0, 14, 0, -7, 0, 1]
  | _ => [1]
def cycL (d : ℕ) : List ℤ := if d = 1 then [-1, 1] else if d = 2 then [1, 1] else lpal (psiL d)
def divs (d : ℕ) : List ℕ := (List.range (d + 1)).filter fun e => decide (e ∣ d)
theorem checkProd : ∀ d < 29, 0 < d →
    (divs d).foldr (fun e r => lmul (cycL e) r) [1] = -1 :: (List.replicate (d - 1) 0 ++ [1]) := by
  decide +kernel
theorem ofL_prod (l : List ℕ) :
    ofL (l.foldr (fun e r => lmul (cycL e) r) [1]) = (l.map fun e => ofL (cycL e)).prod := by
  induction l with
  | nil => simp [ofL]
  | cons a l ih => rw [List.foldr_cons, ofL_lmul, ih, List.map_cons, List.prod_cons]
theorem cyc_eq : ∀ d < 29, 0 < d → ofL (cycL d) = cyclotomic d ℚ := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd h0
    have mono : ∀ (n : ℕ) (a : ℤ), ofL (List.replicate n 0 ++ [a]) = X ^ n * C (a : ℚ) := by
      intro n a
      induction n with
      | zero => simp [ofL]
      | succ n ih =>
        rw [List.replicate_succ, List.cons_append, ofL_cons, ih, pow_succ']
        simp [mul_assoc]
    have rhs : ofL (-1 :: (List.replicate (d - 1) 0 ++ [1])) = X ^ d - 1 := by
      rw [ofL_cons, mono, ← mul_assoc, ← pow_succ', show d - 1 + 1 = d by omega]
      simp
      ring
    have set : (divs d).toFinset = d.divisors := by
      ext e
      simp only [divs, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Nat.mem_divisors]
      constructor
      · exact fun h => ⟨h.2, by omega⟩
      · exact fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd h0 h.1), h.1⟩
    have nd : (divs d).Nodup := List.nodup_range.filter _
    have l : ∏ e ∈ d.divisors, ofL (cycL e) = X ^ d - 1 := by
      rw [← set, List.prod_toFinset _ nd, ← ofL_prod, checkProd d hd h0, rhs]
    have r := prod_cyclotomic_eq_X_pow_sub_one h0 ℚ
    have mem : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    rw [← Finset.mul_prod_erase _ _ mem] at l r
    have rest : ∏ e ∈ d.divisors.erase d, ofL (cycL e)
        = ∏ e ∈ d.divisors.erase d, cyclotomic e ℚ := by
      refine Finset.prod_congr rfl fun e he => ?_
      obtain ⟨ne, he⟩ := Finset.mem_erase.mp he
      have dv := (Nat.mem_divisors.mp he).1
      have lt : e < d := lt_of_le_of_ne (Nat.le_of_dvd h0 dv) ne
      exact ih e lt (by omega) (Nat.pos_of_dvd_of_pos dv h0)
    rw [rest, ← r] at l
    refine mul_right_cancel₀ ?_ l
    exact Finset.prod_ne_zero_iff.mpr fun e _ => cyclotomic_ne_zero e ℚ
noncomputable def psi (d : ℕ) : ℚ[X] := ofL (psiL d)
def psiDeg (d : ℕ) : ℕ := (psiL d).length - 1
theorem psi_monic_deg : ∀ d < 29, 0 < d → (psi d).Monic ∧ (psi d).natDegree = psiDeg d := by
  intro d hd h0
  have gen : ∀ l : List ℤ, l.getLast? = some 1 → (ofL l).Monic ∧ (ofL l).natDegree = l.length - 1 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      cases l with
      | nil =>
        have : a = 1 := by simpa using h
        subst this
        simp [ofL]
      | cons b l =>
        rw [List.getLast?_cons_cons] at h
        obtain ⟨m, n⟩ := ih h
        have ne := m.ne_zero
        have d1 : (X * ofL (b :: l)).natDegree = (b :: l).length := by
          rw [natDegree_X_mul ne, n, List.length_cons, Nat.add_sub_cancel]
        have lt : (C (a : ℚ)).degree < (X * ofL (b :: l)).degree := by
          refine lt_of_le_of_lt degree_C_le ?_
          rw [← natDegree_pos_iff_degree_pos, d1]
          exact Nat.succ_pos _
        rw [ofL_cons]
        refine ⟨(monic_X.mul m).add_of_right lt, ?_⟩
        rw [natDegree_add_eq_right_of_degree_lt lt, d1]
        rfl
  refine gen _ ?_
  have all : ∀ d < 29, 0 < d → (psiL d).getLast? = some 1 := by decide
  exact all d hd h0
noncomputable def zeta (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
noncomputable def beta (d : ℕ) : ℂ := zeta d + (zeta d)⁻¹
theorem zeta_prim (d : ℕ) (h : 0 < d) : IsPrimitiveRoot (zeta d) d :=
  Complex.isPrimitiveRoot_exp d h.ne'
theorem aeval_beta : ∀ d < 29, 0 < d → aeval (beta d) (psi d) = 0 := by
  intro d hd h0
  have p := zeta_prim d h0
  have z0 : zeta d ≠ 0 := p.ne_zero h0.ne'
  rcases Nat.lt_or_ge d 3 with s | s
  · have : d = 1 ∨ d = 2 := by omega
    rcases this with rfl | rfl
    · have : zeta 1 = 1 := by simpa using p.pow_eq_one
      simp [beta, this, psi, psiL, ofL]
      norm_num
    · have : zeta 2 = -1 := by
        have h2 := p.pow_eq_one
        have h1 : zeta 2 ≠ 1 := by simpa using p.pow_ne_one_of_pos_of_lt one_ne_zero one_lt_two
        have : (zeta 2 - 1) * (zeta 2 + 1) = 0 := by linear_combination h2
        rcases mul_eq_zero.mp this with a | a
        · exact absurd (sub_eq_zero.mp a) h1
        · exact eq_neg_of_add_eq_zero_left a
      simp [beta, this, psi, psiL, ofL]
      norm_num
  have r : aeval (zeta d) (cyclotomic d ℚ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (p.isRoot_cyclotomic h0)
  have ne : psiL d ≠ [] := by
    have all : ∀ d < 29, psiL d ≠ [] := by decide
    exact all d hd
  rw [← cyc_eq d hd h0, cycL, if_neg (by omega), if_neg (by omega), aeval_lpal _ z0 _ ne] at r
  exact (mul_eq_zero.mp r).resolve_left (pow_ne_zero _ z0)
theorem psi_irred : ∀ d < 29, 0 < d → Irreducible (psi d) := by
  intro d hd h0
  obtain ⟨m, n⟩ := psi_monic_deg d hd h0
  rcases Nat.lt_or_ge d 3 with s | s
  · refine irreducible_of_degree_eq_one ?_
    have : d = 1 ∨ d = 2 := by omega
    rw [degree_eq_natDegree m.ne_zero, n]
    rcases this with rfl | rfl <;> rfl
  have p := zeta_prim d h0
  have z0 : zeta d ≠ 0 := p.ne_zero h0.ne'
  have root := aeval_beta d hd h0
  have int : IsIntegral ℚ (beta d) := ⟨psi d, m, root⟩
  set q := minpoly ℚ (beta d) with hq
  have qm : q.Monic := minpoly.monic int
  set k := q.natDegree with hk
  let P : ℚ[X] := ∑ i ∈ Finset.range (k + 1), C (q.coeff i) * (X ^ 2 + 1) ^ i * X ^ (k - i)
  have Pz : aeval (zeta d) P = 0 := by
    have e : aeval (zeta d) P = zeta d ^ k * aeval (beta d) q := by
      rw [aeval_eq_sum_range (p := q), Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have ik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have b : zeta d ^ 2 + 1 = zeta d * beta d := by
        unfold beta; field_simp
      rw [map_mul, map_mul, map_pow, map_pow, aeval_C, map_add, map_pow, aeval_X, map_one, b,
        Algebra.smul_def, mul_pow,
        show zeta d ^ k = zeta d ^ i * zeta d ^ (k - i) by rw [← pow_add]; congr 1; omega]
      ring
    rw [e, hq, minpoly.aeval, mul_zero]
  have Pdeg : P.natDegree ≤ 2 * k := by
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    have ik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine le_trans (natDegree_mul_le ..) (le_trans (Nat.add_le_add (natDegree_C_mul_le ..)
      (natDegree_X_pow_le _)) ?_)
    have : ((X ^ 2 + 1 : ℚ[X]) ^ i).natDegree ≤ i * 2 :=
      natDegree_pow_le_of_le i (by rw [← C_1, natDegree_X_pow_add_C])
    omega
  have P0 : P ≠ 0 := by
    intro h
    have c : P.coeff k = P.eval 0 → True := fun _ => trivial
    have top : P.coeff (2 * k) = 1 := by
      rw [finsetSum_coeff, Finset.sum_eq_single k]
      · rw [Nat.sub_self, pow_zero, mul_one, coeff_C_mul]
        have mon : ((X ^ 2 + 1 : ℚ[X]) ^ k).Monic :=
          (by rw [← C_1]; exact monic_X_pow_add_C 1 two_ne_zero : (X ^ 2 + 1 : ℚ[X]).Monic).pow k
        have dg : ((X ^ 2 + 1 : ℚ[X]) ^ k).natDegree = 2 * k := by
          rw [natDegree_pow, ← C_1, natDegree_X_pow_add_C, Nat.mul_comm]
        rw [← dg, mon.coeff_natDegree, hk, qm.coeff_natDegree, mul_one]
      · intro i hi ne
        have ik : i < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) ne
        refine coeff_eq_zero_of_natDegree_lt ?_
        refine lt_of_le_of_lt (le_trans (natDegree_mul_le ..) (Nat.add_le_add
          (le_trans (natDegree_C_mul_le ..) (natDegree_pow_le_of_le i
            (show (X ^ 2 + 1 : ℚ[X]).natDegree ≤ 2 by rw [← C_1, natDegree_X_pow_add_C])))
          (natDegree_X_pow_le _))) (by omega)
      · intro h
        exact absurd (Finset.self_mem_range_succ k) h
    rw [h, coeff_zero] at top
    exact zero_ne_one top
  have dv : cyclotomic d ℚ ∣ P := by
    rw [cyclotomic_eq_minpoly_rat p h0]
    exact minpoly.dvd ℚ _ Pz
  have tot : (cyclotomic d ℚ).natDegree = 2 * psiDeg d := by
    rw [← cyc_eq d hd h0, cycL, if_neg (by omega), if_neg (by omega)]
    have all : ∀ d < 29, 3 ≤ d → (lpal (psiL d)).getLast? = some 1
        ∧ (lpal (psiL d)).length = 2 * psiDeg d + 1 := by decide +kernel
    obtain ⟨last, len⟩ := all d hd s
    have gen : ∀ l : List ℤ, l.getLast? = some 1 → (ofL l).natDegree = l.length - 1 := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro h
        cases l with
        | nil =>
          have : a = 1 := by simpa using h
          subst this
          simp [ofL]
        | cons b l =>
          rw [List.getLast?_cons_cons] at h
          have j := ih h
          have lead : ofL (b :: l) ≠ 0 := by
            have : ∀ m : List ℤ, m.getLast? = some 1 → ofL m ≠ 0 := by
              intro m
              induction m with
              | nil => simp
              | cons x m ih2 =>
                intro hm z
                cases m with
                | nil =>
                  have : x = 1 := by simpa using hm
                  subst this
                  simp [ofL] at z
                | cons y m =>
                  rw [List.getLast?_cons_cons] at hm
                  have c := congrArg (fun p => p /ₘ X) z
                  have d : (ofL (x :: y :: m)) /ₘ X = ofL (y :: m) := by
                    have h := (div_modByMonic_unique (ofL (y :: m)) (C (x : ℚ)) monic_X
                      ⟨(ofL_cons x (y :: m)).symm, lt_of_le_of_lt degree_C_le
                        (by rw [degree_X]; exact zero_lt_one)⟩).1
                    exact h
                  simp only [zero_divByMonic] at c
                  exact ih2 hm (d ▸ c)
            exact this _ h
          have d1 : (X * ofL (b :: l)).natDegree = (b :: l).length := by
            rw [natDegree_X_mul lead, j, List.length_cons, Nat.add_sub_cancel]
          rw [ofL_cons, natDegree_add_eq_right_of_degree_lt, d1]
          · rfl
          refine lt_of_le_of_lt degree_C_le ?_
          rw [← natDegree_pos_iff_degree_pos, d1]
          exact Nat.succ_pos _
    rw [gen _ last, len, Nat.add_sub_cancel]
  have big : psiDeg d ≤ k := by
    have := le_trans (natDegree_le_of_dvd dv P0) Pdeg
    omega
  have qd : q ∣ psi d := minpoly.dvd ℚ _ root
  have eq : q = psi d :=
    eq_of_monic_of_dvd_of_natDegree_le qm m qd (by rw [n]; exact big) |>.symm
  rw [← eq]
  exact minpoly.irreducible int
noncomputable def gg (d : ℕ) : ℚ[X] := C ((-4) ^ psiDeg d) * (psi d).comp (C (65 / 4) - C (1 / 4) * X ^ 2)
def normN (d : ℕ) : ℤ :=
  ((psiL d).foldr (fun a r => (65 * r.1 + a * 4 ^ r.2, r.2 + 1)) ((0 : ℤ), 0)).1
theorem eval_psi (d : ℕ) (h : psiL d ≠ []) :
    (4 : ℚ) ^ psiDeg d * (psi d).eval (65 / 4) = normN d := by
  have key : ∀ l : List ℤ, (l.foldr (fun a r => (65 * r.1 + a * 4 ^ r.2, r.2 + 1))
        ((0 : ℤ), 0)).2 = l.length
      ∧ (4 : ℚ) ^ l.length * (ofL l).eval (65 / 4)
        = 4 * (l.foldr (fun a r => (65 * r.1 + a * 4 ^ r.2, r.2 + 1)) ((0 : ℤ), 0)).1 := by
    intro l
    induction l with
    | nil => simp [ofL]
    | cons a l ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨by rw [List.foldr_cons, List.length_cons, ← h1], ?_⟩
      rw [ofL_cons, List.foldr_cons, List.length_cons]
      dsimp only
      rw [h1, eval_add, eval_C, eval_mul, eval_X, pow_succ]
      push_cast
      linear_combination 65 * h2
  have k := (key (psiL d)).2
  obtain ⟨n, hn⟩ : ∃ n, (psiL d).length = n + 1 :=
    ⟨(psiL d).length - 1, by have := List.length_pos_of_ne_nil h; omega⟩
  rw [hn, pow_succ'] at k
  unfold psiDeg psi normN
  rw [hn, Nat.add_sub_cancel]
  linear_combination (1 / 4 : ℚ) * k
theorem not_square : ∀ d < 29, 0 < d → d ≠ 18 → ¬ IsSquare (normN d : ℚ) := by
  intro d hd h0 ne
  rw [Rat.isSquare_intCast_iff]
  rintro ⟨r, hr⟩
  have all : ∀ d < 29, 0 < d → d ≠ 18 →
      Int.sqrt (normN d) * Int.sqrt (normN d) ≠ normN d := by decide +kernel
  exact all d hd h0 ne ((Int.exists_mul_self _).mp ⟨r, hr.symm⟩)
theorem gg_monic (d : ℕ) (hd : d < 29) (h0 : 0 < d) :
    (gg d).Monic ∧ (gg d).natDegree = 2 * psiDeg d := by
  obtain ⟨m, n⟩ := psi_monic_deg d hd h0
  have i : (C (65 / 4) - C (1 / 4) * X ^ 2 : ℚ[X]) = C (-(1 / 4)) * X ^ 2 + C (65 / 4) := by
    rw [map_neg]; ring
  have dg : (C (65 / 4) - C (1 / 4) * X ^ 2 : ℚ[X]).natDegree = 2 := by
    rw [i, natDegree_add_C, natDegree_C_mul_X_pow 2 _ (by norm_num)]
  have lc : (C (65 / 4) - C (1 / 4) * X ^ 2 : ℚ[X]).leadingCoeff = -(1 / 4) := by
    rw [i, leadingCoeff_add_of_degree_lt', leadingCoeff_C_mul_X_pow]
    rw [degree_C_mul_X_pow 2 (by norm_num : (-(1 / 4) : ℚ) ≠ 0)]
    exact lt_of_le_of_lt degree_C_le (by decide)
  have nd : ((psi d).comp (C (65 / 4) - C (1 / 4) * X ^ 2)).natDegree = 2 * psiDeg d := by
    rw [natDegree_comp, dg, n, Nat.mul_comm]
  constructor
  · unfold gg Monic
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [dg]; norm_num), m.leadingCoeff,
      one_mul, lc, n, ← mul_pow]
    norm_num
  · unfold gg
    rw [natDegree_C_mul (pow_ne_zero _ (by norm_num)), nd]
theorem gg_irred (d : ℕ) (hd : d < 29) (h0 : 0 < d) (ne : d ≠ 18) : Irreducible (gg d) := by
  obtain ⟨m, n⟩ := psi_monic_deg d hd h0
  obtain ⟨gm, gd⟩ := gg_monic d hd h0
  have npos : 0 < psiDeg d := by
    have all : ∀ d < 29, 0 < d → 0 < psiDeg d := by decide
    exact all d hd h0
  have g1 : ¬ IsUnit (gg d) := fun u => by
    have := natDegree_eq_zero_of_isUnit u
    omega
  obtain ⟨p, pm, pi, pd⟩ := exists_monic_irreducible_factor _ g1
  have : Fact (Irreducible p) := ⟨pi⟩
  have : Fact (Irreducible (psi d)) := ⟨psi_irred d hd h0⟩
  set L := AdjoinRoot p with hL
  set α : L := AdjoinRoot.root p with hα
  set b : L := algebraMap ℚ L (65 / 4) - algebraMap ℚ L (1 / 4) * α ^ 2 with hb
  have ap : aeval α p = 0 := by
    rw [aeval_def, show algebraMap ℚ L = AdjoinRoot.of p from Subsingleton.elim _ _]
    exact AdjoinRoot.eval₂_root p
  have gz : aeval α (gg d) = 0 := by
    obtain ⟨q, hq⟩ := pd
    rw [hq, map_mul, ap, zero_mul]
  have bz : aeval b (psi d) = 0 := by
    rw [gg, map_mul, aeval_C, aeval_comp] at gz
    have e : aeval α (C (65 / 4) - C (1 / 4) * X ^ 2 : ℚ[X]) = b := by
      rw [map_sub, map_mul, aeval_C, aeval_C, map_pow, aeval_X]
    rw [e] at gz
    exact (mul_eq_zero.mp gz).resolve_left fun h =>
      pow_ne_zero (psiDeg d) (by norm_num : (-4 : ℚ) ≠ 0) ((map_eq_zero _).mp h)
  let φ : AdjoinRoot (psi d) →ₐ[ℚ] L := AdjoinRoot.liftAlgHom (psi d) (Algebra.ofId ℚ L) b
    (by simpa [aeval_def] using bz)
  have φr : φ (AdjoinRoot.root (psi d)) = b := AdjoinRoot.liftAlgHom_root ..
  have inj : Function.Injective φ := φ.toRingHom.injective
  have pbK := AdjoinRoot.powerBasis m.ne_zero
  have pbL := AdjoinRoot.powerBasis pm.ne_zero
  have dK : Module.finrank ℚ (AdjoinRoot (psi d)) = psiDeg d := by
    rw [(AdjoinRoot.powerBasis m.ne_zero).finrank, AdjoinRoot.powerBasis_dim, n]
  have dL : Module.finrank ℚ L = p.natDegree := by
    exact (AdjoinRoot.powerBasis pm.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim _)
  have : FiniteDimensional ℚ (AdjoinRoot (psi d)) := (AdjoinRoot.powerBasis m.ne_zero).finite
  have : FiniteDimensional ℚ L := (AdjoinRoot.powerBasis pm.ne_zero).finite
  have mult : psiDeg d ∣ p.natDegree := by
    letI : Algebra (AdjoinRoot (psi d)) L := φ.toRingHom.toAlgebra
    have : IsScalarTower ℚ (AdjoinRoot (psi d)) L :=
      IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
    rw [← dK, ← dL]
    exact ⟨_, (Module.finrank_mul_finrank ℚ (AdjoinRoot (psi d)) L).symm⟩
  have le : p.natDegree ≤ 2 * psiDeg d := gd ▸ natDegree_le_of_dvd pd gm.ne_zero
  have pos : 0 < p.natDegree := pi.natDegree_pos
  have two : p.natDegree = psiDeg d ∨ p.natDegree = 2 * psiDeg d := by
    obtain ⟨k, hk⟩ := mult
    have k0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, Nat.mul_zero] at hk; omega
      · exact h
    have k2 : k ≤ 2 := by
      rw [hk, Nat.mul_comm 2] at le
      exact Nat.le_of_mul_le_mul_left le npos
    rcases (show k = 1 ∨ k = 2 by omega) with h | h <;> rw [h] at hk
    · left; omega
    · right; omega
  rcases two with h | h
  swap
  · have : p = gg d := eq_of_monic_of_dvd_of_natDegree_le pm gm pd (by omega) |>.symm
    exact this ▸ pi
  exfalso
  have sur : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap)
      (by rw [dK, dL, h])).mp inj
  obtain ⟨z, hz⟩ := sur α
  set r := AdjoinRoot.root (psi d) with hr
  have sq : z * z = algebraMap ℚ _ 65 - algebraMap ℚ _ 4 * r := by
    refine inj ?_
    rw [map_mul, hz, map_sub, map_mul, φ.commutes, φ.commutes, φr, hb]
    have a : algebraMap ℚ L 4 * algebraMap ℚ L (65 / 4) = algebraMap ℚ L 65 := by
      rw [← map_mul]; norm_num
    have c : algebraMap ℚ L 4 * algebraMap ℚ L (1 / 4) = 1 := by
      rw [← map_mul]; norm_num
    linear_combination a - α ^ 2 * c
  have norm : Algebra.norm ℚ (algebraMap ℚ (AdjoinRoot (psi d)) 65
      - algebraMap ℚ _ 4 * r) = normN d := by
    set pb := AdjoinRoot.powerBasis m.ne_zero with hpb
    have gen : pb.gen = r := AdjoinRoot.powerBasis_gen _
    have dim : pb.dim = psiDeg d := by rw [hpb, AdjoinRoot.powerBasis_dim, n]
    have mp : minpoly ℚ pb.gen = psi d := by
      have h := AdjoinRoot.minpoly_root (f := psi d) m.ne_zero
      rw [m.leadingCoeff, inv_one, C_1, mul_one] at h
      rw [gen, hr]
      convert h using 2
      exact Subsingleton.elim _ _
    have mat : Algebra.leftMulMatrix pb.basis (algebraMap ℚ _ 65 - algebraMap ℚ _ 4 * r)
        = (4 : ℚ) • (Matrix.scalar _ (65 / 4) - Algebra.leftMulMatrix pb.basis pb.gen) := by
      rw [map_ofNat (algebraMap ℚ (AdjoinRoot (psi d))) 65,
        map_ofNat (algebraMap ℚ (AdjoinRoot (psi d))) 4, map_sub, map_mul, map_ofNat, map_ofNat,
        gen, smul_sub]
      congr 1
      · ext i j
        rw [Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.ofNat_apply]
        split <;> norm_num
      · rw [Algebra.smul_def, map_ofNat]
    refine (Algebra.norm_eq_matrix_det pb.basis _).trans ?_
    rw [mat, Matrix.det_smul, ← Matrix.eval_charpoly,
      charpoly_leftMulMatrix, Fintype.card_fin, dim]
    have ne' : psiL d ≠ [] := by
      have all : ∀ d < 29, psiL d ≠ [] := by decide
      exact all d hd
    refine Eq.trans ?_ (eval_psi d ne')
    congr 2
  refine not_square d hd h0 ne ⟨Algebra.norm ℚ z, ?_⟩
  rw [← norm, ← sq, map_mul]
end LeapsInBounds.Proofs.BookRamsey717
