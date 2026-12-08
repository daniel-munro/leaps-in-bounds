module

public import LeapsInBounds.Proofs.BookRamseyGen.Graph

/-!
# R(B_m, B_n) <= N, generic cell: the row-deficit identity

`rhoAct u = ∑_v t(uv)` equals `Prof.rho (cl u) (stOf u)`, where `stOf u` lists the red
neighbours of `u` per class.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def rhoAct (u : V) : ℤ := ∑ v, tdef G u v

/-- Red neighbours of `u` in each class `0..k-1`. -/
def stOf (cl : V → ℕ) (k : ℕ) (u : V) : List ℕ :=
  (List.range k).map (fun b => #(univ.filter (fun w => G.Adj u w ∧ cl w = b)))

theorem tdef_point (u v : V) :
    tdef G u v = (CR : ℤ) * ar G u v + ab G u v * (degR G u + degR G v + CB + 2 - Fintype.card V)
      - (1 - (if v = u then 1 else 0)) * cRR G u v := by
  by_cases h : v = u
  · subst v; simp [tdef, ar_self, ab_self]
  have ne : u ≠ v := Ne.symm h
  by_cases adj : G.Adj u v
  · have h1 : ar G u v = 1 := by simp [ar, adj]
    have h2 : ab G u v = 0 := by rw [ab_of_ne G ne, h1]; ring
    simp only [tdef, h1, h2, h, ite_false]; ring
  · have h1 : ar G u v = 0 := by simp [ar, adj]
    have h2 : ab G u v = 1 := by rw [ab_of_ne G ne, h1]; ring
    have b := (counts_blue G ne adj).2.1
    simp only [tdef, h1, h2, h, ite_false]; linarith

omit [Cell] [DecidableEq V] in
theorem sum_cRR (u : V) : ∑ v, cRR G u v = ∑ w, ar G u w * degR G w := by
  simp only [cRR, degR]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  rw [ar_symm G v w]

omit [Cell] [DecidableEq V] in
theorem cRR_self (u : V) : cRR G u u = degR G u := by
  simp only [cRR, degR]
  apply sum_congr rfl
  intro w _
  simp [ar]

theorem rhoAct_formula (u : V) :
    rhoAct G u = (CR : ℤ) * degR G u +
      ∑ v, ab G u v * (degR G u + degR G v + CB + 2 - Fintype.card V) - ∑ w, ar G u w * (degR G w - 1) := by
  have e : rhoAct G u = ∑ v, ((CR : ℤ) * ar G u v +
      ab G u v * (degR G u + degR G v + CB + 2 - Fintype.card V)) -
      (∑ v, cRR G u v - cRR G u u) := by
    rw [rhoAct]
    simp only [tdef_point G u, sub_mul, one_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq',
      mem_univ, ite_true]
  rw [e, sum_cRR, cRR_self, sum_add_distrib, ← mul_sum]
  have : ∑ w, ar G u w * (degR G w - 1) = ∑ w, ar G u w * degR G w - degR G u := by
    simp only [mul_sub, mul_one, sum_sub_distrib, degR]
  rw [this, degR]

omit [Cell] in
theorem foldl_eq_sum (f : ℤ → ℕ → ℤ) (g : ℕ → ℤ) (hf : ∀ acc b, f acc b = acc + g b) (l : List ℕ)
    (init : ℤ) : l.foldl f init = init + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => simp only [List.foldl, hf, ih, List.map_cons, List.sum_cons]; ring

omit [Cell] in
theorem list_range_sum (g : ℕ → ℤ) (k : ℕ) : ((List.range k).map g).sum = ∑ b ∈ range k, g b := by
  induction k with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- Red neighbours of `u` in class `b`. -/
def sCnt (cl : V → ℕ) (u : V) (b : ℕ) : ℤ := (#(univ.filter (fun w => G.Adj u w ∧ cl w = b)) : ℤ)

omit [Cell] [DecidableEq V] in
theorem stOf_getD (cl : V → ℕ) (k : ℕ) (u : V) {b : ℕ} (hb : b < k) :
    ((stOf G cl k u).getD b 0 : ℤ) = sCnt G cl u b := by
  simp [stOf, sCnt, List.getD_eq_getElem?_getD, hb]

omit [Cell] [DecidableEq V] in
theorem sum_ar_class (cl : V → ℕ) (k : ℕ) (hcl : ∀ v, cl v < k) (u : V) (F : ℕ → ℤ) :
    ∑ w, ar G u w * F (cl w) = ∑ b ∈ range k, sCnt G cl u b * F b := by
  rw [← sum_fiberwise_of_maps_to (g := cl) (t := range k) (fun v _ => mem_range.mpr (hcl v))]
  apply sum_congr rfl
  intro b _
  have : ∀ w ∈ univ.filter (fun w => cl w = b), ar G u w * F (cl w) = F b * ar G u w := by
    intro w hw; rw [(mem_filter.mp hw).2]; ring
  rw [sum_congr rfl this, ← mul_sum, mul_comm]
  congr 1
  simp only [ar, sCnt, sum_boole, filter_filter]
  congr 2
  ext w; simp [and_comm]

omit [Cell] in
theorem sum_ab_class (cl : V → ℕ) (k : ℕ) (hcl : ∀ v, cl v < k) (u : V) (F : ℕ → ℤ) :
    ∑ w, ab G u w * F (cl w) = ∑ b ∈ range k,
      ((#(univ.filter (fun v => cl v = b)) : ℤ) - (if b = cl u then 1 else 0) - sCnt G cl u b) * F b := by
  have e : ∀ w, ab G u w * F (cl w) = (if w = u then 0 else 1) * F (cl w) - ar G u w * F (cl w) := by
    intro w; simp only [ab]; ring
  have first : ∑ w, (if w = u then (0 : ℤ) else 1) * F (cl w) = ∑ b ∈ range k,
      ((#(univ.filter (fun v => cl v = b)) : ℤ) - (if b = cl u then 1 else 0)) * F b := by
    rw [← sum_fiberwise_of_maps_to (g := cl) (t := range k) (fun v _ => mem_range.mpr (hcl v))]
    apply sum_congr rfl
    intro b _
    have : ∀ w ∈ univ.filter (fun w => cl w = b), (if w = u then (0 : ℤ) else 1) * F (cl w) =
        F b * (if w = u then 0 else 1) := by
      intro w hw; rw [(mem_filter.mp hw).2]; ring
    rw [sum_congr rfl this, ← mul_sum]
    have c : ∑ w ∈ univ.filter (fun w => cl w = b), (if w = u then (0 : ℤ) else 1) =
        (#(univ.filter (fun v => cl v = b)) : ℤ) - (if b = cl u then 1 else 0) := by
      rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one, filter_filter]
      by_cases hb : b = cl u
      · have : univ.filter (fun w => cl w = b ∧ ¬ w = u) = (univ.filter (fun w => cl w = b)).erase u := by
          ext w; simp [and_comm]
        rw [this, card_erase_of_mem (by simp [hb]), ite_eq_left_of_eq_true _ _ (eq_true hb)]
        have : 0 < #(univ.filter (fun w => cl w = b)) := card_pos.mpr ⟨u, by simp [hb]⟩
        push_cast [Nat.cast_sub this]; ring
      · have : univ.filter (fun w => cl w = b ∧ ¬ w = u) = univ.filter (fun w => cl w = b) := by
          ext w; simp only [mem_filter, mem_univ, true_and]
          constructor
          · exact fun h => h.1
          · intro h; refine ⟨h, ?_⟩; rintro rfl; exact hb h.symm
        rw [this, ite_eq_right_of_eq_false _ _ (eq_false hb)]; ring
    rw [c]; ring
  simp only [e]
  rw [sum_sub_distrib, first, sum_ar_class G cl k hcl u F, ← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  ring

/-- The row-deficit identity against the computational core. -/
theorem rhoAct_eq_prof (p : Prof) (cl : V → ℕ) (hcl : ∀ v, cl v < p.k)
    (hsz : ∀ b, b < p.k → (#(univ.filter (fun v => cl v = b)) : ℤ) = p.h b)
    (hdeg : ∀ u, degR G u = p.d (cl u)) (hN : (Fintype.card V : ℤ) = NV) (u : V) :
    rhoAct G u = p.rho (cl u) (stOf G cl p.k u) := by
  rw [rhoAct_formula, Prof.rho]
  rw [foldl_eq_sum _ (fun b => (((p.h b : ℤ) - (if b = cl u then 1 else 0) - ((stOf G cl p.k u).getD b 0 : ℤ)) *
      (p.d (cl u) + p.d b + (CB : ℤ) + 2 - NV) - ((stOf G cl p.k u).getD b 0 : ℤ) * (p.d b - 1)))
    (by intro acc b; ring)]
  rw [list_range_sum]
  have hv : ∀ v, degR G u + degR G v + CB + 2 - Fintype.card V = (fun b => p.d (cl u) + p.d b + (CB : ℤ) + 2 - NV) (cl v) := by
    intro v; simp only [hdeg, hN]
  have hw : ∀ w, degR G w - 1 = (fun b => p.d b - 1) (cl w) := by intro w; simp only [hdeg]
  simp only [hv, hw]
  have A := sum_ab_class G cl p.k hcl u (fun b => p.d (cl u) + p.d b + (CB : ℤ) + 2 - NV)
  have B := sum_ar_class G cl p.k hcl u (fun b => p.d b - 1)
  rw [A, B, hdeg u, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro b hb
  have hb' := mem_range.mp hb
  rw [stOf_getD G cl p.k u hb', hsz b hb']

end LeapsInBounds.Proofs.BookRamseyGen
