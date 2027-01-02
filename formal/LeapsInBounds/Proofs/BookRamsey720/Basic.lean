module

public import LeapsInBounds.Proofs.BookRamseyRow4.Local
public import LeapsInBounds.Proofs.BookRamsey520.Degree

@[expose] public section

/-!
# A two-colouring on 55 vertices with red and blue page caps 6 and 19
-/

namespace LeapsInBounds.Proofs.BookRamsey720

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

abbrev V := Fin 55
abbrev Graph := V → V → ℤ

def loss (A : Graph) (k : ℤ) (x : V) := k - deg A x
def mass (A : Graph) (k : ℤ) := ∑ x, loss A k x
def near (A : Graph) (k : ℤ) (x : V) := ∑ y, A x y * loss A k y
def D (A : Graph) := deficit 6 19 A
def row (A : Graph) := rowDeficit 6 19 A
def spent (A : Graph) (x : V) := ∑ y, A x y * D A x y
def contacts (A : Graph) (s : Finset V) (i : V) := ∑ j ∈ s, A i j

variable {A : Graph} {i j : V}

theorem row_eq (A : Graph) (k : ℤ) (i : V) :
    row A i = beta 55 6 19 k + (4*k-94)*loss A k i - (loss A k i)^2 -
      mass A k + 2*near A k i := by
  rw [row, deficit_row_sum]
  simp only [mass, near, loss, beta, mul_sub, sum_sub_distrib, ← sum_mul, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, show (∑ j, A i j) = deg A i from rfl]
  norm_num
  ring

variable (h : Avoiding 6 19 A)
include h

theorem flip {c : ℤ} (e : A i j = c) : A j i = c := (h.symm _ _).trans e
theorem nonneg (i j : V) : 0 ≤ A i j := BookRamseyRow4.A_nonneg h i j
theorem bit (i j : V) : A i j ≤ 1 := by have := h.binary i j; omega

theorem comm (i j : V) : common A i j = common A j i := by
  unfold common
  exact sum_congr rfl fun k _ => by rw [h.symm i k, h.symm k j, mul_comm]

theorem dsymm (i j : V) : D A i j = D A j i := by
  by_cases e : i = j
  · rw [e]
  unfold D deficit
  rw [ite_eq_right e, ite_eq_right (Ne.symm e), h.symm i j, comm h i j]
  ring

theorem dd (i : V) : D A i i = 0 := deficit_diag h i
theorem dn (i j : V) : 0 ≤ D A i j := deficit_nonnegative h i j
theorem rn (i : V) : 0 ≤ row A i := row_deficit_nonnegative h i

theorem red (e : A i j = 1) : common A i j = 6 - D A i j := red_common h _ _ e

omit h in
theorem blue (ne : i ≠ j) (e : A i j = 0) :
    common A i j = deg A i + deg A j - 34 - D A i j := by
  simpa [D] using blue_pair_red_common (A:=A) 6 19 i j ne e

theorem nei_sum (i : V) (f : V → ℤ) :
    ∑ j ∈ redNeighbors A i, f j = ∑ j, A i j * f j := by
  rw [redNeighbors, sum_filter]
  exact sum_congr rfl fun j _ => by rcases h.binary i j with e|e <;> simp [e]

theorem near_nei (k : ℤ) (i : V) : ∑ j ∈ redNeighbors A i, loss A k j = near A k i :=
  nei_sum h i _

theorem spent_nei (i : V) : ∑ j ∈ redNeighbors A i, D A i j = spent A i :=
  nei_sum h i _

theorem contacts_nei (o i : V) : contacts A (redNeighbors A o) i = common A o i := by
  rw [contacts, nei_sum h]
  exact sum_congr rfl fun j _ => by rw [h.symm i j]

theorem sn (i : V) : 0 ≤ spent A i :=
  sum_nonneg fun j _ => mul_nonneg (nonneg h i j) (dn h i j)

theorem ds (e : A i j = 1) : D A i j ≤ spent A i := by
  rw [← spent_nei h]
  exact single_le_sum (fun x _ => dn h _ x) (mem_redNeighbors.mpr e)

theorem sr (i : V) : spent A i ≤ row A i := by
  exact sum_le_sum fun j _ => mul_le_of_le_one_left (dn h i j) (bit h i j)

theorem spent_even (i : V) : Even (spent A i) := by
  let f := fun x y => A i x * A x y * A i y
  have fs (x y) : f x y = f y x := by dsimp [f]; rw [h.symm x y]; ring
  have fd (x) : f x x = 0 := by simp [f, h.loopless]
  obtain ⟨n,hn⟩ := BookRamsey520.even_sym_sum f fs fd
  have e : spent A i = 6 * deg A i - ∑ x, ∑ y, f x y := by
    rw [spent, deg, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    have eq : ∑ y, f x y = A i x * common A i x := by
      rw [common, mul_sum]
      exact sum_congr rfl fun y _ => by dsimp [f]; rw [h.symm y x]; ring
    rw [eq]
    rcases h.binary i x with a|a
    · simp [a]
    rw [red h a, a]; ring
  refine ⟨3 * deg A i - n, ?_⟩
  rw [e, hn]; ring

theorem mass_odd : ∃ n : ℤ, mass A 23 = 2*n+1 := by
  obtain ⟨m,em⟩ := BookRamsey520.even_sym_sum A h.symm h.loopless
  refine ⟨632-m,?_⟩
  unfold mass loss deg
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, em]
  norm_num; ring

variable {k : ℤ} (mx : ∀ i, deg A i ≤ k)
include mx

theorem near_le (i : V) : near A k i + loss A k i ≤ mass A k := by
  have z (j : V) : A i j * loss A k j + (if i = j then loss A k i else 0) ≤ loss A k j := by
    by_cases e : i = j
    · subst j; simp [h.loopless]
    rw [ite_eq_right e, add_zero]
    exact mul_le_of_le_one_left (sub_nonneg.mpr (mx j)) (bit h i j)
  have r := sum_le_sum (s:=univ) fun j _ => z j
  simpa only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, near, mass] using r

theorem near_nn (i : V) : 0 ≤ near A k i :=
  sum_nonneg fun j _ => mul_nonneg (nonneg h i j) (sub_nonneg.mpr (mx j))

theorem loss_sq (i : V) :
    (loss A k i)^2 + (96-4*k)*loss A k i ≤ beta 55 6 19 k + mass A k := by
  linarith only [near_le h mx i, row_eq A k i, rn h i]

end LeapsInBounds.Proofs.BookRamsey720
