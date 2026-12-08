module

public import LeapsInBounds.Proofs.BookRamseyGen.Rho

/-!
# R(B_m, B_n) <= N, generic cell: the state enumeration is complete and duplicate-free

`Prof.comps bs n` lists every list `l` with `l ≤ bs` pointwise and `sum l = n`, each once. The deficit is
non-negative on a graph without red `B_m` and blue `B_n`, and every row deficit has the parity `parBit` of its degree.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

omit [Cell] in
theorem mem_comps : ∀ (bs : List ℕ) (n : ℕ) (l : List ℕ), List.Forall₂ (· ≤ ·) l bs → l.sum = n →
    l ∈ Prof.comps bs n
  | [], n, l, h, hs => by
    cases h
    simp only [List.sum_nil] at hs
    subst hs
    simp [Prof.comps]
  | b :: bs, n, l, h, hs => by
    cases h with
    | cons hx ht =>
      rename_i x l'
      simp only [List.sum_cons] at hs
      simp only [Prof.comps, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨x, by omega, l', mem_comps bs (n - x) l' ht (by omega), rfl⟩

omit [Cell] in
theorem nodup_comps : ∀ (bs : List ℕ) (n : ℕ), (Prof.comps bs n).Nodup
  | [], n => by
    unfold Prof.comps
    split <;> simp
  | b :: bs, n => by
    unfold Prof.comps
    rw [List.nodup_flatMap]
    refine ⟨fun x _ => (nodup_comps bs (n - x)).map (fun _ _ h => List.cons_injective h), ?_⟩
    refine (List.nodup_range).imp ?_
    intro x y hxy
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro l ⟨l1, _, rfl⟩ ⟨l2, _, h⟩
    exact hxy (List.cons_eq_cons.mp h).1.symm

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Cell] [DecidableEq V] in
theorem cRR_card (u v : V) : cRR G u v = (#(univ.filter (fun w => G.Adj u w ∧ G.Adj v w)) : ℤ) := by
  simp only [cRR, ar, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro w _
  split_ifs <;> simp_all

omit [Cell] in
theorem cBB_card (u v : V) :
    cBB G u v = (#(univ.filter (fun w => Gᶜ.Adj u w ∧ Gᶜ.Adj v w)) : ℤ) := by
  simp only [cBB, ab, ar, card_filter, Nat.cast_sum, SimpleGraph.compl_adj]
  apply sum_congr rfl
  intro w _
  by_cases h1 : w = u <;> by_cases h2 : w = v <;> by_cases h3 : G.Adj u w <;> by_cases h4 : G.Adj v w <;>
    simp_all [eq_comm]

omit [Cell] [DecidableEq V] in
theorem book_cap {H : SimpleGraph V} [DecidableRel H.Adj] {m : ℕ} (avoid : ¬ LeapsInBounds.BookRamsey.HasBook H m)
    {u v : V} (adj : H.Adj u v) : #(univ.filter (fun w => H.Adj u w ∧ H.Adj v w)) < m := by
  by_contra! h
  obtain ⟨s, hs, hm⟩ := exists_subset_card_eq h
  exact avoid ⟨u, v, adj, s, hm, fun w hw => (mem_filter.mp (hs hw)).2⟩

theorem tdef_nonneg (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) (u v : V) : 0 ≤ tdef G u v := by
  by_cases h : v = u
  · subst v; simp [tdef, ar_self, ab_self]
  have ne : u ≠ v := Ne.symm h
  by_cases adj : G.Adj u v
  · have h1 : ar G u v = 1 := by simp [ar, adj]
    have h2 : ab G u v = 0 := by rw [ab_of_ne G ne, h1]; ring
    have c := book_cap red adj
    rw [← Nat.cast_lt (α := ℤ), ← cRR_card] at c
    simp only [tdef, h1, h2, CR, zero_mul, one_mul, add_zero]; have := Cell.m_pos; have := Cell.n_pos; omega
  · have h1 : ar G u v = 0 := by simp [ar, adj]
    have h2 : ab G u v = 1 := by rw [ab_of_ne G ne, h1]; ring
    have cadj : Gᶜ.Adj u v := by simp [SimpleGraph.compl_adj, ne, adj]
    have c := book_cap blue cadj
    rw [← Nat.cast_lt (α := ℤ), ← cBB_card] at c
    simp only [tdef, h1, h2, CB, zero_mul, one_mul, zero_add]; have := Cell.m_pos; have := Cell.n_pos; omega

omit [Cell] [Fintype V] in
theorem ab_symm (u v : V) : ab G u v = ab G v u := by
  simp only [ab, ar_symm G u v]
  by_cases h : u = v
  · subst v; rfl
  · simp [h, Ne.symm h]

omit [Cell] [DecidableEq V] in
/-- A symmetric function with zero diagonal has an even double sum. -/
theorem even_double_sum [LinearOrder V] (f : V → V → ℤ) (sym : ∀ v w, f v w = f w v)
    (diag : ∀ v, f v v = 0) : ∃ z, ∑ v, ∑ w, f v w = 2 * z := by
  refine ⟨∑ v, ∑ w, if v < w then f v w else 0, ?_⟩
  have split (v w : V) : f v w = (if v < w then f v w else 0) + (if w < v then f w v else 0) := by
    rcases lt_trichotomy v w with h | rfl | h
    · simp [h, h.not_gt]
    · simp [diag]
    · simp [h, h.not_gt, sym v w]
  conv_lhs => rw [show (∑ v, ∑ w, f v w) = ∑ v, ∑ w, ((if v < w then f v w else 0) +
      (if w < v then f w v else 0)) from by simp only [← split]]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun v w => if w < v then f w v else 0)]
  ring

omit [Cell] in
theorem sum_ab (u : V) : ∑ v, ab G u v = (Fintype.card V : ℤ) - 1 - degR G u := by
  have e : ∀ v, ab G u v = 1 - (if v = u then 1 else 0) - ar G u v := by
    intro v; unfold ab; split_ifs <;> ring
  simp only [e, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, degR, sum_const, card_univ, nsmul_eq_mul,
    mul_one]

/-- Row-deficit parity: `rho_u = CR d + CB (N - 1 - d) - 2 e_R(N_R(u)) - 2 e_B(N_B(u))`. -/
theorem rhoAct_par [LinearOrder V] (u : V) :
    ∃ z, rhoAct G u = (CR : ℤ) * degR G u + (CB : ℤ) * ((Fintype.card V : ℤ) - 1 - degR G u) - 2 * z := by
  obtain ⟨x, hx⟩ := even_double_sum (fun v w => ar G u v * ar G u w * ar G v w)
    (by intro v w; rw [ar_symm G v w]; ring) (by intro v; simp [ar_self])
  obtain ⟨y, hy⟩ := even_double_sum (fun v w => ab G u v * ab G u w * ab G v w)
    (by intro v w; rw [ab_symm G v w]; ring) (by intro v; simp [ab_self])
  have e : rhoAct G u = (CR : ℤ) * ∑ v, ar G u v + (CB : ℤ) * ∑ v, ab G u v -
      ∑ v, ∑ w, ar G u v * ar G u w * ar G v w - ∑ v, ∑ w, ab G u v * ab G u w * ab G v w := by
    simp only [rhoAct, tdef, cRR, cBB, mul_sub, mul_sum, sum_sub_distrib, sum_add_distrib, mul_assoc, mul_comm (CR : ℤ), mul_comm (CB : ℤ)]
    simp only [← sum_mul]; ring
  refine ⟨x + y, ?_⟩
  rw [e, hx, hy, ← sum_ab G u, degR]; ring

end LeapsInBounds.Proofs.BookRamseyGen
