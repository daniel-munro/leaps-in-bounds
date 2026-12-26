module
public import LeapsInBounds.Proofs.BookRamsey717.Poly
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Dynamics.PeriodicPts.Lemmas
@[expose] public section
open Polynomial Matrix Finset
namespace LeapsInBounds.Proofs.BookRamsey717
variable {β : Type*} [Fintype β] [DecidableEq β]
structure Two (W : β → β → ℕ) : Prop where
  symm : ∀ u v, W u v = W v u
  diag : ∀ u, W u u = 0
  sum : ∀ u, ∑ v, W u v = 2
  small : Fintype.card β ≤ 28
def ind (a x : β) : ℕ := if x = a then 1 else 0
def IsWalk (W : β → β → ℕ) (s : ℤ → β) : Prop :=
  ∀ k x, W (s (k + 1)) x = ind (s k) x + ind (s (k + 2)) x
variable {W : β → β → ℕ}
theorem two_nbrs (h : Two W) (u : β) : ∃ a b, ∀ x, W u x = ind a x + ind b x := by
  set m : Multiset β := ∑ v, Multiset.replicate (W u v) v with hm
  have c : ∀ x, m.count x = W u x := fun x => by
    rw [hm, Multiset.count_sum']
    simp only [Multiset.count_replicate]
    rw [sum_ite_eq']
    simp
  have card : m.card = 2 := by
    rw [hm, Multiset.card_sum]
    simp only [Multiset.card_replicate]
    exact h.sum u
  obtain ⟨a, b, e⟩ := Multiset.card_eq_two.mp card
  refine ⟨a, b, fun x => ?_⟩
  rw [← c, e, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, add_comm]
  rfl
theorem ind_inj {a b : β} (h : ∀ x, ind a x = ind b x) : a = b := by
  have := h a
  unfold ind at this
  rw [if_pos rfl] at this
  split at this
  · assumption
  · omega
theorem walk_exists (h : Two W) (u : β) : ∃ s, IsWalk W s ∧ s 0 = u := by
  choose n1 n2 hn using two_nbrs h
  let other : β → β → β := fun q p => if p = n1 q then n2 q else n1 q
  have row : ∀ q p, W q p ≠ 0 → ∀ x, W q x = ind p x + ind (other q p) x := by
    intro q p ne x
    by_cases e : p = n1 q
    · simp only [other, if_pos e]
      rw [hn q x, e]
    · have : p = n2 q := by
        rw [hn q p] at ne
        unfold ind at ne
        rw [if_neg e] at ne
        by_contra c
        rw [if_neg c] at ne
        exact ne rfl
      simp only [other, if_neg e]
      rw [hn q x, this, add_comm]
  have back : ∀ q p, W q p ≠ 0 → other q (other q p) = p := by
    intro q p ne
    have ne' : W q (other q p) ≠ 0 := by
      rw [row q p ne]
      simp [ind]
    refine ind_inj fun x => ?_
    have a := row q _ ne' x
    rw [row q p ne] at a
    omega
  let D := {d : β × β // W d.1 d.2 ≠ 0}
  have nx : ∀ d : D, W d.1.2 (other d.1.2 d.1.1) ≠ 0 := by
    intro d
    have a : W d.1.2 d.1.1 ≠ 0 := by rw [h.symm]; exact d.2
    rw [row _ _ a]
    simp [ind]
  let next : D → D := fun d => ⟨(d.1.2, other d.1.2 d.1.1), nx d⟩
  have inj : Function.Injective next := by
    intro d e q
    have q1 : d.1.2 = e.1.2 := congrArg (fun z : D => z.1.1) q
    have q2 : other d.1.2 d.1.1 = other e.1.2 e.1.1 := congrArg (fun z : D => z.1.2) q
    have a : W d.1.2 d.1.1 ≠ 0 := by rw [h.symm]; exact d.2
    have b : W d.1.2 e.1.1 ≠ 0 := by rw [q1, h.symm]; exact e.2
    have : d.1.1 = e.1.1 := by
      rw [← q1] at q2
      rw [← back _ _ a, ← back _ _ b, q2]
    exact Subtype.ext (Prod.ext this q1)
  let σ : Equiv.Perm D := Equiv.ofBijective next (Finite.injective_iff_bijective.mp inj)
  have first : W u (n1 u) ≠ 0 := by
    rw [hn u]
    simp [ind]
  let d0 : D := ⟨(u, n1 u), first⟩
  refine ⟨fun k => ((σ ^ k) d0).1.1, fun k x => ?_, rfl⟩
  have step : ∀ k : ℤ, (σ ^ (k + 1)) d0 = next ((σ ^ k) d0) := fun k => by
    rw [add_comm, zpow_add, zpow_one]; rfl
  set d := (σ ^ k) d0 with hd
  have a : W d.1.2 d.1.1 ≠ 0 := by rw [h.symm]; exact d.2
  have e1 : ((σ ^ (k + 1)) d0).1.1 = d.1.2 := by rw [step]
  have e2 : ((σ ^ (k + 2)) d0).1.1 = other d.1.2 d.1.1 := by
    rw [show k + 2 = (k + 1) + 1 by ring, step, step]
  dsimp only
  rw [e1, e2, ← hd]
  exact row _ _ a x
theorem walk_unique {s t : ℤ → β} (hs : IsWalk W s) (ht : IsWalk W t) (h0 : s 0 = t 0)
    (h1 : s 1 = t 1) : ∀ k, s k = t k := by
  have both : ∀ k : ℤ, s k = t k ∧ s (k + 1) = t (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [add_assoc]
      refine ind_inj fun x => ?_
      have a := hs k x
      rw [ih.2, ht k x, ← ih.1] at a
      exact (Nat.add_left_cancel a).symm
    | pred k ih =>
      have c : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
      refine ⟨?_, by rw [c]; exact ih.1⟩
      refine ind_inj fun x => ?_
      have a := hs (-(k : ℤ) - 1) x
      have b := ht (-(k : ℤ) - 1) x
      have e : -(k : ℤ) - 1 + 2 = -(k : ℤ) + 1 := by ring
      rw [c, e, ih.1, ih.2] at a
      rw [c, e, a] at b
      exact Nat.add_right_cancel b
  exact fun k => (both k).1
theorem walk_shift {s : ℤ → β} (hs : IsWalk W s) (c : ℤ) : IsWalk W fun k => s (k + c) := by
  intro k x
  have := hs (k + c) x
  simpa only [add_right_comm] using this
theorem walk_rev {s : ℤ → β} (hs : IsWalk W s) (c : ℤ) : IsWalk W fun k => s (c - k) := by
  intro k x
  have := hs (c - k - 2) x
  have a : c - k - 2 + 1 = c - (k + 1) := by ring
  have b : c - k - 2 + 2 = c - k := by ring
  have d : c - k - 2 = c - (k + 2) := by ring
  rw [a, b, d] at this
  rw [this, add_comm]
theorem walk_period (h : Two W) {s : ℤ → β} (hs : IsWalk W s) :
    ∃ l : ℕ, 2 ≤ l ∧ l ≤ 28 ∧ (∀ k, s (k + l) = s k) ∧
      Set.InjOn (fun i : ℕ => s i) (range l) := by
  have ex : ∃ n : ℕ, 0 < n ∧ ∃ i : ℤ, s (i + n) = s i := by
    obtain ⟨i, j, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun i : ℕ => s i
    rcases lt_or_gt_of_ne ne with l | l
    · exact ⟨j - i, by omega, i, by rw [show (i : ℤ) + ((j - i : ℕ) : ℤ) = j by omega, e]⟩
    · exact ⟨i - j, by omega, j, by rw [show (j : ℤ) + ((i - j : ℕ) : ℤ) = i by omega, e]⟩
  classical
  set m := Nat.find ex with hm
  obtain ⟨mpos, i, e⟩ := Nat.find_spec ex
  rw [← hm] at mpos e
  have least : ∀ n : ℕ, 0 < n → ∀ j : ℤ, s (j + n) = s j → m ≤ n :=
    fun n np j q => Nat.find_min' ex ⟨np, j, q⟩
  have adj : ∀ k : ℤ, W (s (k + 1)) (s k) ≠ 0 := fun k => by
    rw [hs k]; simp [ind]
  have nel : ∀ k : ℤ, s (k + 1) ≠ s k := fun k q => by
    have := adj k
    rw [q, h.diag] at this
    exact this rfl
  have per : ∀ k, s (k + m) = s k := by
    have r : ∀ x, ind (s (i - 1)) x + ind (s (i + 1)) x
        = ind (s (i + m - 1)) x + ind (s (i + m + 1)) x := by
      intro x
      have a := hs (i - 1) x
      have b := hs (i + m - 1) x
      rw [show i - 1 + 1 = i by ring, show i - 1 + 2 = i + 1 by ring] at a
      rw [show i + m - 1 + 1 = i + m by ring, show i + m - 1 + 2 = i + m + 1 by ring, e] at b
      rw [← a, b]
    have next : s (i + m + 1) = s (i + 1) := by
      by_contra c
      have m1 : m ≠ 1 := fun q => by
        rw [q] at e
        exact nel i (by simpa using e)
      have o : s (i + m + 1) = s (i - 1) := by
        have := r (s (i + m + 1))
        unfold ind at this
        rw [if_neg c, if_pos rfl] at this
        split_ifs at this <;> first | assumption | omega
      have o' : s (i + m - 1) = s (i + 1) := by
        have := r (s (i + 1))
        unfold ind at this
        rw [if_pos rfl, if_neg (Ne.symm c)] at this
        split_ifs at this <;> first | (symm; assumption) | omega
      rcases (show m = 2 ∨ 3 ≤ m by omega) with q | q
      · have two : W (s (i + 1)) (s i) = 2 := by
          have a := hs i (s i)
          have e2 : s (i + 2) = s i := by rw [q] at e; simpa using e
          rw [e2] at a
          simpa [ind] using a
        have full : ∀ x, W (s i) x = ind (s (i + 1)) x + ind (s (i + 1)) x := by
          intro x
          rw [h.symm] at two
          by_cases z : x = s (i + 1)
          · rw [z, two]; simp [ind]
          · have le : W (s i) x + W (s i) (s (i + 1)) ≤ ∑ v, W (s i) v := by
              rw [← sum_pair (f := fun v => W (s i) v) z]
              exact sum_le_sum_of_subset (subset_univ _)
            rw [h.sum, two] at le
            simp only [ind, if_neg z]
            omega
        have b := hs (i - 1) (s (i + 1))
        rw [show i - 1 + 1 = i by ring, show i - 1 + 2 = i + 1 by ring, full] at b
        have : s (i - 1) = s (i + 1) := by
          unfold ind at b
          rw [if_pos rfl] at b
          split_ifs at b <;> first | (symm; assumption) | omega
        exact c (o.trans this)
      · have := least (m - 2) (by omega) (i + 1) (by
          rw [show i + 1 + ((m - 2 : ℕ) : ℤ) = i + m - 1 by omega]
          exact o')
        omega
    have all := walk_unique (walk_shift hs (i + m)) (walk_shift hs i)
      (by simp only [zero_add]; exact e)
      (by
        rw [show (1 : ℤ) + (i + m) = i + m + 1 by ring, add_comm 1 i]
        exact next)
    intro k
    have := all (k - i)
    rwa [show k - i + (i + m) = k + m by ring, show k - i + i = k by ring] at this
  have inj : Set.InjOn (fun i : ℕ => s i) (range m) := by
    intro a ha b hb q
    rw [coe_range, Set.mem_Iio] at ha hb
    rcases lt_trichotomy a b with l | l | l
    · have := least (b - a) (by omega) a
        (by rw [show (a : ℤ) + ((b - a : ℕ) : ℤ) = b by omega]; exact q.symm)
      omega
    · exact l
    · have := least (a - b) (by omega) b
        (by rw [show (b : ℤ) + ((a - b : ℕ) : ℤ) = a by omega]; exact q)
      omega
  refine ⟨m, ?_, ?_, per, inj⟩
  · rcases (show m = 1 ∨ 2 ≤ m by omega) with q | q
    · exact absurd (per 0) (by rw [q]; exact nel 0)
    · exact q
  · have := card_le_card_of_injOn (s := range m) (t := univ) (fun i : ℕ => s i)
      (fun _ _ => mem_univ _) inj
    rw [card_range, card_univ] at this
    exact le_trans this h.small
def mat (W : β → β → ℕ) : Matrix β β ℚ := of fun u v => (W u v : ℚ)
def ev (a : β) : β → ℚ := Pi.single a 1
theorem mat_symm (h : Two W) : (mat W)ᵀ = mat W := by
  ext u v
  simp [mat, h.symm]
theorem aeval_symm (h : Two W) (p : ℚ[X]) : (aeval (mat W) p)ᵀ = aeval (mat W) p := by
  induction p using Polynomial.induction_on' with
  | add p q a b => rw [map_add, transpose_add, a, b]
  | monomial n a =>
    rw [aeval_monomial, ← Algebra.smul_def, transpose_smul, transpose_pow, mat_symm h]
theorem dot_swap (h : Two W) (p : ℚ[X]) (x y : β → ℚ) :
    (aeval (mat W) p *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (aeval (mat W) p *ᵥ y) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, aeval_symm h]
theorem mat_walk (h : Two W) {s : ℤ → β} (hs : IsWalk W s) (k : ℤ) :
    mat W *ᵥ ev (s (k + 1)) = ev (s k) + ev (s (k + 2)) := by
  funext x
  rw [ev, mulVec_single_one, Pi.add_apply]
  show (W x (s (k + 1)) : ℚ) = _
  rw [h.symm, hs k x]
  simp [ind, ev, Pi.single_apply]
theorem cheb_walk (h : Two W) {s : ℤ → β} (hs : IsWalk W s) (n : ℕ) :
    aeval (mat W) (Chebyshev.C ℚ n) *ᵥ ev (s 0) = ev (s n) + ev (s (-n)) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Nat.cast_zero, Chebyshev.C_zero, map_ofNat, neg_zero, ofNat_mulVec, two_smul]
  | one =>
    rw [Nat.cast_one, Chebyshev.C_one, aeval_X]
    have := mat_walk h hs (-1)
    rw [show (-1 : ℤ) + 1 = 0 by ring, show (-1 : ℤ) + 2 = 1 by ring] at this
    rw [this, add_comm]
  | more n a b =>
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, Chebyshev.C_add_two, map_sub,
      map_mul, aeval_X, sub_mulVec, ← mulVec_mulVec,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, b, a, mulVec_add]
    have p := mat_walk h hs n
    have q := mat_walk h hs (-(n : ℤ) - 2)
    rw [show -(n : ℤ) - 2 + 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
      show -(n : ℤ) - 2 + 2 = -(n : ℤ) by ring,
      show -(n : ℤ) - 2 = -((n : ℤ) + 2) by ring] at q
    rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring] at q ⊢
    rw [p, q]
    abel
def chebL : ℕ → List ℤ
  | 0 => [2]
  | 1 => [0, 1]
  | n + 2 => ladd (0 :: chebL (n + 1)) ((chebL n).map ((-1) * ·))
theorem ofL_cheb (n : ℕ) : ofL (chebL n) = Chebyshev.C ℚ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Nat.cast_zero, Chebyshev.C_zero]
    simp [chebL, ofL, map_ofNat]
  | one =>
    rw [Nat.cast_one, Chebyshev.C_one]
    simp [chebL, ofL]
  | more n a b =>
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, Chebyshev.C_add_two, chebL,
      ofL_ladd, ofL_smul, ofL_cons, a, b]
    push_cast
    simp only [map_neg, map_one, map_zero]
    ring
def psiProd (l : List ℕ) : List ℤ := l.foldr (fun d r => lmul (psiL d) r) [1]
theorem ofL_psiProd (l : List ℕ) : ofL (psiProd l) = (l.map psi).prod := by
  induction l with
  | nil => simp [psiProd, ofL]
  | cons a l ih =>
    unfold psiProd at ih ⊢
    rw [List.foldr_cons, ofL_lmul, ih, List.map_cons, List.prod_cons]
    rfl
def divs' (l : ℕ) : List ℕ := (divs l).filter fun d => decide (d ≠ 0)
theorem cheb_id : ∀ l < 29, 2 ≤ l →
    (ladd (lmul (ladd (chebL l) [-2]) (if l % 2 = 0 then lmul (psiL 1) (psiL 2) else psiL 1))
      ((lmul (psiProd (divs' l)) (psiProd (divs' l))).map ((-1) * ·))).all (· == 0) = true := by
  decide +kernel
theorem ofL_zero (l : List ℤ) (h : l.all (· == 0) = true) : ofL l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [ofL_cons, ih h.2, h.1]
    simp
noncomputable def Psi : ℚ[X] := ((divs' 28 ++ (List.range 29).filter fun d =>
  decide (d ≠ 0 ∧ ¬ d ∣ 28)).map psi).prod
theorem mem_Psi (d : ℕ) (hd : d < 29) (h0 : d ≠ 0) :
    d ∈ divs' 28 ++ (List.range 29).filter fun d => decide (d ≠ 0 ∧ ¬ d ∣ 28) := by
  rw [List.mem_append]
  by_cases q : d ∣ 28
  · left
    simp [divs', divs, q, h0, hd]
  · right
    simp [q, h0, hd]
theorem Psi_nodup : (divs' 28 ++ (List.range 29).filter fun d =>
    decide (d ≠ 0 ∧ ¬ d ∣ 28)).Nodup := by decide
theorem Psi_kills (h : Two W) : aeval (mat W) Psi = 0 := by
  refine ext_of_mulVec_single fun u => ?_
  rw [zero_mulVec]
  obtain ⟨s, hs, s0⟩ := walk_exists h u
  obtain ⟨l, l2, l28, per, -⟩ := walk_period h hs
  have c : aeval (mat W) (Chebyshev.C ℚ l - 2) *ᵥ ev u = 0 := by
    have a : s l = u := by rw [← s0, ← zero_add (l : ℤ), per]
    have b : s (-l) = u := by rw [← s0, ← per (-l), neg_add_cancel]
    rw [map_sub, sub_mulVec, ← s0, cheb_walk h hs, a, b, s0, map_ofNat, ofNat_mulVec, two_smul,
      sub_self]
  set R := ofL (psiProd (divs' l)) with hR
  have sq : aeval (mat W) (R * R) *ᵥ ev u = 0 := by
    have id := ofL_zero _ (cheb_id l (by omega) l2)
    rw [ofL_ladd, ofL_smul, ofL_lmul, ofL_lmul, ofL_ladd, ofL_cheb] at id
    have two : ofL [-2] = -2 := by simp [ofL, map_ofNat]
    rw [two, ← sub_eq_add_neg] at id
    set E := ofL (if l % 2 = 0 then lmul (psiL 1) (psiL 2) else psiL 1)
    have e : R * R = E * (Chebyshev.C ℚ l - 2) := by
      simp only [Int.cast_neg, Int.cast_one, map_neg, map_one] at id
      rw [hR]
      linear_combination -id
    rw [e, map_mul, ← mulVec_mulVec, c, mulVec_zero]
  have half : aeval (mat W) R *ᵥ ev u = 0 := by
    refine dotProduct_self_eq_zero.mp ?_
    rw [dot_swap h, mulVec_mulVec, ← map_mul, sq, dotProduct_zero]
  have dv : R ∣ Psi := by
    rw [hR, ofL_psiProd]
    have sp : List.Subperm (divs' l) (divs' 28 ++ (List.range 29).filter fun d =>
        decide (d ≠ 0 ∧ ¬ d ∣ 28)) := by
      refine List.subperm_of_subset ((List.nodup_range.filter _).filter _) ?_
      intro d hd
      have : d ∣ l ∧ d ≠ 0 ∧ d < l + 1 := by
        simp only [divs', divs, List.mem_filter, List.mem_range, decide_eq_true_eq] at hd
        exact ⟨hd.1.2, hd.2, hd.1.1⟩
      exact mem_Psi d (by omega) this.2.1
    obtain ⟨t, perm, sub⟩ := sp
    rw [← (perm.map psi).prod_eq]
    exact (sub.map psi).prod_dvd_prod
  obtain ⟨T, hT⟩ := dv
  show aeval (mat W) Psi *ᵥ ev u = 0
  rw [hT, mul_comm, map_mul, ← mulVec_mulVec, half, mulVec_zero]
end LeapsInBounds.Proofs.BookRamsey717
