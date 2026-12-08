module

public import LeapsInBounds.Statements.BookRamsey
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.ZMod
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.NumberTheory.Real.Irrational

/-!
# Book Ramsey upper bounds at gaps three and four

Proves two parameterized upper-bound families against
`LeapsInBounds.BookRamsey.UpperBound`:
- Gap four: `R(B_{n-4}, B_n) ≤ 4n - 7` for even `n ≥ 6` whenever an odd prime
  `q ≠ 17` divides `4n + 9` (yielding `(4, 8) ≤ 25` and `(6, 10) ≤ 33`).
- Gap three: `R(B_{n-3}, B_n) ≤ 4n - 5` for `n ≥ 4` with `n - 1` nonsquare
  (yielding `(4, 7) ≤ 23`, `(5, 8) ≤ 27`, `(6, 9) ≤ 31`, and `(8, 11) ≤ 39`).

The codegree-rigidity and trace methods extend Dai and Lin (arXiv:2606.07214)
and Kalfus and Lidický (arXiv:2606.05629).
-/

namespace LeapsInBounds.Proofs.BookRamseyGap34
open Finset LeapsInBounds.BookRamsey

section Rigidity
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def a (i j : V) : ℤ := if G.Adj i j then 1 else 0
private def d (i : V) := ∑ j, a G i j
private def c (i j : V) := ∑ k, a G i k * a G j k

omit [DecidableEq V] in
private theorem count (i j : V) :
    c G i j = (#(univ.filter (fun k => G.Adj i k ∧ G.Adj j k)) : ℤ) := by
  simp only [c, a, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro k _
  split_ifs <;> simp_all

omit [DecidableEq V] in
private theorem cap {m : ℕ} (avoid : ¬ HasBook G m) {i j} (edge : G.Adj i j) :
    c G i j < m := by
  rw [count]
  by_contra! h
  obtain ⟨s, hs, hm⟩ := exists_subset_card_eq (Nat.cast_le.mp h)
  exact avoid ⟨i, j, edge, s, hm, fun k hk => (mem_filter.mp (hs hk)).2⟩

private theorem blue_count {i j : V} (ne : i ≠ j) (na : ¬ G.Adj i j) :
    c Gᶜ i j = Fintype.card V - (2 : ℤ) - d G i - d G j + c G i j := by
  have point (k : V) : a Gᶜ i k * a Gᶜ j k =
      1 - (if k = i then 1 else 0) - (if k = j then 1 else 0) -
      a G i k - a G j k + a G i k * a G j k := by
    by_cases hi : k = i
    · subst k; simp [a, SimpleGraph.compl_adj, ne, ne.symm, na, G.adj_comm j i]
    by_cases hj : k = j
    · subst k; simp [a, SimpleGraph.compl_adj, ne, ne.symm, na]
    simp only [a, SimpleGraph.compl_adj]
    split_ifs <;> simp_all
  simp [c, d, point, sum_add_distrib, sum_sub_distrib]
  ring

omit [DecidableEq V] in
private theorem walk_sum : ∑ i, ∑ j, c G i j = ∑ k, d G k ^ 2 := by
  unfold c
  simp_rw [sum_comm (f := fun j k => a G _ k * a G j k), ← mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp_rw [show ∀ i, a G i k = a G k i by intro i; simp [a, G.adj_comm i k]]
  rw [← sum_mul, pow_two, d]

private def budget (t b : ℤ) (i j : V) : ℤ :=
  (if j = i then d G i else 0) + t * a G i j +
  (d G i + d G j - b) * a Gᶜ i j

private theorem blue_degree (i : V) : d Gᶜ i = Fintype.card V - 1 - d G i := by
  have point (j : V) : a Gᶜ i j = 1 - (if j = i then 1 else 0) - a G i j := by
    by_cases h : j = i
    · subst j; simp [a]
    by_cases e : G.Adj i j <;> simp [a, SimpleGraph.compl_adj, h, Ne.symm h, e]
  simp [d, point, sum_sub_distrib]

private theorem budget_sum (t b : ℤ) : ∑ i, ∑ j, budget G t b i j =
    ∑ i, (d G i + t * d G i + (2*d G i - b) * d Gᶜ i) := by
  have swap : (∑ i, ∑ j, d G j * a Gᶜ i j) = ∑ i, d G i * d Gᶜ i := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    congr! 2 with i
    simp [d, a, Gᶜ.adj_comm _ i]
  unfold d at swap
  unfold budget
  simp only [sub_mul, add_mul, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ,
    ite_true, swap, ← mul_sum, d, two_mul]

end Rigidity

section Gap34
variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def deficit (r : ℤ) (i j : V) := a G i j * (r - c G i j)

omit [LinearOrder V] in
private theorem deficit_nn {r : ℕ} (avoid : ¬ HasBook G (r+1)) (i j : V) :
    0 ≤ deficit G r i j := by
  by_cases h : G.Adj i j
  · have := cap G avoid h
    simp [deficit, a, h]; omega
  · simp [deficit, a, h]

/-- The row counts each triangle through i twice, once in either orientation. -/
private theorem row_parity (r : ℤ) (i : V) :
    (∑ j, deficit G r i j) % 2 = (d G i * r) % 2 := by
  let w (j k : V) := a G i j * (a G i k * a G j k)
  let half (j k : V) := if j < k then w j k else 0
  have split (j k : V) : w j k = half j k + half k j := by
    rcases lt_trichotomy j k with h | rfl | h
    · simp [half, h, h.not_gt]
    · simp [half, w, a]
    · simp [half, h, h.not_gt, w, a, G.adj_comm k j]; split_ifs <;> simp_all
  have walks : (∑ j, a G i j * c G i j) = 2 * ∑ j, ∑ k, half j k := by
    conv_lhs => simp only [c, mul_sum]
    change (∑ j, ∑ k, w j k) = _
    simp_rw [split, sum_add_distrib]
    rw [sum_comm (f := fun j k => half k j), two_mul]
  simp only [deficit, mul_sub, sum_sub_distrib, ← sum_mul, walks, d]
  omega

private theorem slack_split (r b : ℤ) (i j : V) :
    budget G r (Fintype.card V - 2 - b) i j - c G i j =
      deficit G r i j + deficit Gᶜ b i j := by
  by_cases h : i = j
  · subst j
    have diag : c G i i = d G i := by unfold c d; congr 1; ext k; simp [a]
    simp [budget, deficit, a, diag]
  by_cases e : G.Adj i j
  · simp [budget, deficit, a, e, SimpleGraph.compl_adj, Ne.symm h]
  · rw [deficit, deficit, blue_count G h e]
    simp [budget, a, h, Ne.symm h, e, SimpleGraph.compl_adj]; ring

private def row (r b : ℤ) (i : V) := (∑ j, deficit G r i j) + ∑ j, deficit Gᶜ b i j

private theorem balance (r b : ℤ) :
    ∑ i, (row G r b i + (d G i ^ 2 -
      (d G i + r*d G i + (2*d G i - (Fintype.card V - 2 - b))*d Gᶜ i))) = 0 := by
  have split (i : V) : row G r b i =
      ∑ j, (budget G r (Fintype.card V - 2 - b) i j - c G i j) := by
    simp [row, slack_split, sum_add_distrib]
  simp_rw [split, sum_add_distrib, sum_sub_distrib, budget_sum, walk_sum]
  ring

/-- If the degree penalty plus row deficits vanishes only at the desired degree
and zero deficit, the global balance forces every pair to attain its budget. -/
private theorem rigid {r b : ℕ} {k : ℤ} (red : ¬ HasBook G (r+1))
    (blue : ¬ HasBook Gᶜ (b+1))
    (localBound : ∀ i, ∀ x y : ℤ, 0 ≤ x → 0 ≤ y →
      x % 2 = (d G i * r) % 2 → y % 2 = (d Gᶜ i * b) % 2 →
      let cost := x + y + (d G i ^ 2 - (d G i + r*d G i +
        (2*d G i - (Fintype.card V - 2 - b))*d Gᶜ i))
      0 ≤ cost ∧ (cost = 0 → d G i = k ∧ x+y = 0)) :
    (∀ i, d G i = k) ∧ ∀ i j, c G i j = budget G r (Fintype.card V - 2 - b) i j := by
  have point i := localBound i _ _ (sum_nonneg fun j _ => deficit_nn G red i j)
    (sum_nonneg fun j _ => deficit_nn Gᶜ blue i j) (row_parity G r i) (row_parity Gᶜ b i)
  have tight i := (point i).2 ((sum_eq_zero_iff_of_nonneg (fun j _ => (point j).1)).mp
    (balance G r b) i (mem_univ i))
  refine ⟨fun i => (tight i).1, fun i j => ?_⟩
  have nn j := add_nonneg (deficit_nn G red i j) (deficit_nn Gᶜ blue i j)
  have z := (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp
    (by rw [sum_add_distrib]; exact (tight i).2) j (mem_univ j)
  have := slack_split G r b i j
  omega

private theorem rigid_four {t : ℕ} (size : Fintype.card V = 8*t+17)
    (red : ¬ HasBook G (2*t+2)) (blue : ¬ HasBook Gᶜ (2*t+6)) :
    (∀ i, d G i = 4*t+8) ∧ ∀ i j, c G i j = budget G (2*t+1) (6*t+10) i j := by
  have h := rigid G (r := 2*t+1) (b := 2*t+5) (k := 4*t+8) red blue
  rw [size] at h
  push_cast at h
  ring_nf at h ⊢
  apply h
  intro i x y hx hy hr hb
  rw [blue_degree, size] at *
  push_cast at *
  let e := d G i - (4*(t:ℤ)+8)
  have oddR : x % 2 = d G i % 2 := by
    convert hr using 1; ring_nf; omega
  have oddB : y % 2 = d G i % 2 := by
    convert hb using 1; ring_nf; omega
  have aux : 0 ≤ x+y+(3*e^2+4*e) ∧
      (x+y+(3*e^2+4*e) = 0 → e = 0 ∧ x+y = 0) := by
    by_cases hz : e = 0
    · simp [hz]; omega
    by_cases hm : e = -1
    · have : d G i = 4*(t:ℤ)+7 := by dsimp [e] at hm; omega
      rw [this] at oddR oddB
      norm_num [hm]; omega
    have pos : 0 < 3*e^2+4*e := by
      by_cases hp : e < 0
      · have : e ≤ -2 := by omega
        nlinarith [mul_nonneg_of_nonpos_of_nonpos (show e ≤ 0 by omega) (show e+2 ≤ 0 by omega)]
      · nlinarith [sq_nonneg e, show 1 ≤ e by omega]
    omega
  dsimp [e] at aux
  constructor
  · nlinarith [aux.1]
  · intro zero
    obtain ⟨h₁,h₂⟩ := aux.2 (by linarith only [zero])
    exact ⟨by linarith, h₂⟩

-- An affine transform of the adjacency matrix, with a separate diagonal shift.
private def affine (u v : ℤ) := Matrix.of (fun i j => u * a G i j + v)

omit [LinearOrder V] in
private theorem affine_square (u v : ℤ) (i j : V) :
    (affine G u v * affine G u v) i j =
      u^2 * c G i j + u*v*(d G i + d G j) + Fintype.card V*v^2 := by
  rw [Matrix.mul_apply]
  have term (k : V) : affine G u v i k * affine G u v k j =
      u^2*(a G i k*a G j k) + u*v*a G i k + u*v*a G j k + v^2 := by
    simp only [affine, Matrix.of_apply]
    rw [show a G k j = a G j k by simp [a, G.adj_comm k j]]
    ring
  simp [term, sum_add_distrib, ← mul_sum, c, d]; ring

private theorem exclude_four {t q : ℕ} (size : Fintype.card V = 8*t+17)
    (red : ¬ HasBook G (2*t+2)) (blue : ¬ HasBook Gᶜ (2*t+6))
    (prime : q.Prime) (odd : q ≠ 2) (exception : q ≠ 17) (dvd : q ∣ 8*t+33) : False := by
  have : Fact q.Prime := ⟨prime⟩
  obtain ⟨deg,sat⟩ := rigid_four G size red blue
  let M := affine G 8 (-3) + (20 : ℤ) • (1 : Matrix V V ℤ)
  have sq (i j) : (M * M) i j = (8*(t : ℤ)+33) * (if i = j then 17 else 1) := by
    simp only [M, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, affine_square, sat, size]
    simp only [budget, deg, affine, Matrix.of_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    by_cases h : i = j
    · subst j; simp [a]; ring
    · by_cases e : G.Adj i j <;> simp [a, SimpleGraph.compl_adj, h, Ne.symm h, e] <;> ring
  let N := M.map (Int.castRingHom (ZMod q))
  have vanish : ((8*t+33 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr dvd
  push_cast at vanish
  have nil : IsNilpotent N := by
    refine ⟨2, ?_⟩
    rw [pow_two]
    change (M.map _) * (M.map _) = _
    rw [← Matrix.map_mul]
    ext i j
    simp [sq, vanish]
  have tr := (Matrix.isNilpotent_trace_of_isNilpotent nil).eq_zero
  have diag (i : V) : N i i = 17 := by
    change ((M i i : ℤ) : ZMod q) = 17
    have : M i i = 17 := by simp only [M, affine, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply, a, G.loopless.irrefl, ite_false, smul_eq_mul]; decide
    rw [this]; norm_num
  change ∑ i, N i i = 0 at tr
  simp only [diag, sum_const, card_univ, size, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at tr
  have bad : (272 : ZMod q) = 0 := by linear_combination 17 * vanish - tr
  have divides : q ∣ 2^4*17 := (ZMod.natCast_eq_zero_iff 272 q).mp (by exact_mod_cast bad)
  rcases prime.dvd_mul.mp divides with h | h
  · exact odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow h))
  · exact exception ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp h)

private theorem rigid_three {t : ℕ} (size : Fintype.card V = 4*t+11)
    (red : ¬ HasBook G (t+1)) (blue : ¬ HasBook Gᶜ (t+4)) :
    (∀ i, d G i = 2*t+4) ∧ ∀ i j, c G i j = budget G t (3*t+6) i j := by
  have h := rigid G (r := t) (b := t+3) (k := 2*t+4) red blue
  rw [size] at h
  push_cast at h
  ring_nf at h ⊢
  apply h
  intro i x y hx hy hr hb
  rw [blue_degree, size] at *
  push_cast at *
  let e := d G i - (2*(t:ℤ)+4)
  have pos : 0 ≤ e*(e-1) := by
    by_cases he : 1 ≤ e
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  constructor
  · dsimp [e] at pos; nlinarith
  · intro zero
    have z : x+y+3*(e*(e-1)) = 0 := by dsimp [e]; linarith only [zero]
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    have prod : e*(e-1) = 0 := by omega
    rcases mul_eq_zero.mp prod with h0 | h1
    · dsimp [e] at h0; constructor <;> omega
    · have deg : d G i = 2*(t:ℤ)+5 := by dsimp [e] at h1; omega
      rw [deg] at hr hb
      ring_nf at hr hb
      omega

/-- Center A+I and clear the denominator p. Its square is s*(p²I-pJ);
the row sums vanish, so multiplying once more gives the cubic relation. -/
private theorem exclude_three {t : ℕ} (size : Fintype.card V = 4*t+11)
    (red : ¬ HasBook G (t+1)) (blue : ¬ HasBook Gᶜ (t+4))
    (ns : ¬ IsSquare (t+3)) : False := by
  classical
  obtain ⟨deg,sat⟩ := rigid_three G size red blue
  let p : ℤ := 4*t+11
  let k : ℤ := 2*t+5
  let s : ℤ := t+3
  let M := affine G p (-k) + p • (1 : Matrix V V ℤ)
  let J : Matrix V V ℤ := Matrix.of (fun _ _ => 1)
  have sq : M*M = (s*p^2) • (1 : Matrix V V ℤ) - (s*p) • J := by
    ext i j
    simp only [M, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, affine_square, sat, size,
      Matrix.sub_apply, J, Matrix.of_apply]
    simp only [budget, deg, affine, Matrix.of_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, p,k,s]
    by_cases h : i = j
    · subst j; simp [a]; ring
    · by_cases e : G.Adj i j <;> simp [a, SimpleGraph.compl_adj, h, Ne.symm h, e] <;> ring
  have kill : M*J = 0 := by
    ext i j
    simp only [M, Matrix.add_apply, Matrix.mul_apply,
      Matrix.smul_apply, smul_eq_mul, affine, J, Matrix.of_apply, mul_one,
      sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, Matrix.zero_apply]
    rw [show (∑ j, a G i j) = d G i from rfl, deg, size]
    simp [Matrix.one_apply]; push_cast [p,k]; ring
  have cubic : M*(M*M) = (s*p^2) • M := by
    rw [sq, mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one, kill, smul_zero, sub_zero]
  let R := M.map (Int.castRingHom ℝ)
  have sym : R.IsHermitian := by
    ext i j
    simp only [R, M, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, affine, Matrix.conjTranspose_apply, Matrix.one_apply, a, G.adj_comm j i, eq_comm, Matrix.of_apply, star_trivial]
  let C := Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) (star sym.eigenvectorUnitary)
  have diag : C R = Matrix.diagonal sym.eigenvalues := sym.conjStarAlgAut_star_eigenvectorUnitary
  have cubR : R*(R*R) = ((s*p^2 : ℤ) : ℝ) • R := by
    dsimp only [R]
    rw [← Matrix.map_mul, ← Matrix.map_mul, cubic]
    ext i j
    change (((s*p^2) * M i j : ℤ) : ℝ) = _
    push_cast; rfl
  have cubD := congrArg C cubR
  simp only [map_mul, map_smul, diag, Matrix.diagonal_mul_diagonal] at cubD
  let root := Real.sqrt (t+3)
  have hr : root^2 = (t:ℝ)+3 := Real.sq_sqrt (by positivity)
  have signs i : ∃ z : ℤ, sym.eigenvalues i = z * ((p:ℝ)*root) := by
    have eq := congrArg (fun m : Matrix V V ℝ => m i i) cubD
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul] at eq
    have fac : sym.eigenvalues i * (sym.eigenvalues i - p*root) *
        (sym.eigenvalues i + p*root) = 0 := by
      push_cast [s] at eq
      linear_combination eq - sym.eigenvalues i * (p:ℝ)^2 * hr
    rcases mul_eq_zero.mp fac with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by push_cast; linarith⟩
    · exact ⟨-1, by push_cast; linarith⟩
  choose z hz using signs
  have trace := sym.trace_eq_sum_eigenvalues
  simp only [hz] at trace
  have tr : R.trace = (Fintype.card V : ℝ) * (p-k) := by
    change (∑ i, ((M i i : ℤ) : ℝ)) = _
    simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, affine, Matrix.of_apply, a, G.loopless.irrefl, ite_false, mul_zero, zero_add, mul_one, sum_const, card_univ, nsmul_eq_mul]; push_cast; ring
  rw [tr,size] at trace
  push_cast at trace
  have irr := irrational_sqrt_natCast_iff.mpr ns
  have zcast : ((∑ i, z i : ℤ) : ℝ) = ∑ i, (z i : ℝ) := by push_cast; rfl
  change _ = ∑ i, (z i : ℝ) * ((p:ℝ)*root) at trace
  rw [← sum_mul, ← zcast] at trace
  let Z := ∑ i, z i
  change _ = (Z:ℝ)*((p:ℝ)*root) at trace
  have hp : (p:ℝ) = 4*t+11 := by simp [p]
  have hk : (k:ℝ) = 2*t+5 := by simp [k]
  have lin : (Z:ℝ)*root = p-k := by
    apply mul_left_cancel₀ (show (p:ℝ) ≠ 0 by rw [hp]; positivity)
    rw [hp] at trace ⊢
    linarith only [trace]
  have nz : (Z:ℝ) ≠ 0 := by intro h; rw [h,zero_mul,hp,hk] at lin; linarith
  apply irr
  refine ⟨((p-k:ℤ):ℚ)/Z, ?_⟩
  push_cast
  change _ = root
  apply (div_eq_iff nz).mpr
  linarith only [lin]

end Gap34

/-- Even parameter, discriminant divisible by a trace-obstructing prime. -/
private theorem upperBound_sub_four (n q : ℕ) (hn : 6 ≤ n) (even : Even n) (hq : q.Prime)
    (odd : q ≠ 2) (exception : q ≠ 17) (dvd : q ∣ 4*n+9) :
    UpperBound (n-4) n (4*n-7) := by
  classical
  obtain ⟨k,hk⟩ := even
  obtain ⟨t,rfl⟩ : ∃ t, n = 2*t+6 := ⟨k-3, by omega⟩
  intro G
  by_contra! h
  exact exclude_four G (t := t) (by simp; omega) (by simpa [show 2*t+6-4 = 2*t+2 by omega] using h.1)
    h.2 hq odd exception (by convert dvd using 1; ring)

/-- Nonsquare obstruction for books differing by three pages. -/
private theorem upperBound_sub_three (n : ℕ) (hn : 4 ≤ n) (ns : ¬ IsSquare (n-1)) :
    UpperBound (n-3) n (4*n-5) := by
  classical
  obtain ⟨t,rfl⟩ : ∃ t, n = t+4 := ⟨n-4, by omega⟩
  intro G
  by_contra! h
  exact exclude_three G (t := t) (by simp; omega) (by simpa using h.1) h.2 (by simpa using ns)

public section

theorem upper_4_8 : UpperBound 4 8 25 :=
  upperBound_sub_four 8 41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem upper_6_10 : UpperBound 6 10 33 :=
  upperBound_sub_four 10 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem upper_4_7 : UpperBound 4 7 23 :=
  upperBound_sub_three 7 (by decide) (by
    rintro ⟨j, hj⟩
    by_cases h : j ≤ 2
    · have := Nat.mul_self_le_mul_self h; omega
    · have := Nat.mul_self_le_mul_self (show 3 ≤ j by omega); omega)

theorem upper_5_8 : UpperBound 5 8 27 :=
  upperBound_sub_three 8 (by decide) (by
    rintro ⟨j, hj⟩
    by_cases h : j ≤ 2
    · have := Nat.mul_self_le_mul_self h; omega
    · have := Nat.mul_self_le_mul_self (show 3 ≤ j by omega); omega)

theorem upper_6_9 : UpperBound 6 9 31 :=
  upperBound_sub_three 9 (by decide) (by
    rintro ⟨j, hj⟩
    by_cases h : j ≤ 2
    · have := Nat.mul_self_le_mul_self h; omega
    · have := Nat.mul_self_le_mul_self (show 3 ≤ j by omega); omega)

theorem upper_8_11 : UpperBound 8 11 39 :=
  upperBound_sub_three 11 (by decide) (by
    rintro ⟨j, hj⟩
    by_cases h : j ≤ 3
    · have := Nat.mul_self_le_mul_self h; omega
    · have := Nat.mul_self_le_mul_self (show 4 ≤ j by omega); omega)

end

end LeapsInBounds.Proofs.BookRamseyGap34
