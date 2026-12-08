module

public import LeapsInBounds.Proofs.BookRamseyGen.Parts

/-!
# R(B_m, B_n) <= N, generic cell: soundness of the rows `pairs`, `red`, `rho`
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [LinearOrder V] in
omit [Cell] [DecidableEq V] in
theorem sum_filter_pairs (Q : V × V → Prop) [DecidablePred Q] (g : V → V → ℤ) :
    ∑ x ∈ univ.filter Q, g x.1 x.2 = ∑ u, ∑ v, if Q (u, v) then g u v else 0 := by
  rw [sum_filter, Fintype.sum_prod_type]

omit [Cell] [Fintype V] [DecidableEq V] [LinearOrder V] in
theorem colN_cases (u v : V) : colN G u v = 0 ∨ colN G u v = 1 := by
  unfold colN; split_ifs <;> simp

omit [Cell] [LinearOrder V] in
/-- Ordered pairs of distinct vertices in classes `a`, `b`. -/
theorem pairs_card (cl : V → ℕ) (a b : ℕ) :
    #(univ.filter (fun x : V × V => x.1 ≠ x.2 ∧ cl x.1 = a ∧ cl x.2 = b)) =
      #(univ.filter (fun v => cl v = a)) * (#(univ.filter (fun v => cl v = b)) - (if b = a then 1 else 0)) := by
  set A := univ.filter (fun v => cl v = a)
  by_cases h : b = a
  · subst h
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), Nat.mul_sub_one, ← offDiag_card]
    congr 1
    ext x; simp only [mem_filter, mem_univ, true_and, mem_offDiag, A]; tauto
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), Nat.sub_zero, ← card_product]
    congr 1
    ext x; simp only [mem_filter, mem_univ, true_and, mem_product, A]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; refine ⟨fun e => h (by rw [← h2, ← h1, e]), h1, h2⟩

omit [LinearOrder V] in
theorem row_pairs {p : Prof} {cl : V → ℕ} (F : Fits G p cl) {a b : ℕ} (ha : a < p.k) (hb : b < p.k) :
    rowVal G p cl (p.row (.pairs a b)) = (p.row (.pairs a b)).2 := by
  have hk := F.hk
  simp only [rowVal, Prof.row, Prof.bits, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_append, List.sum_append]
  rw [pPartE G F (by omega) (by decide) (fun _ => 1), pPartE G F (by omega) (by decide) (fun _ => 1)]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  have hc := pairs_card cl a b
  have split : #(univ.filter (fun x : V × V => x.1 ≠ x.2 ∧ cl x.1 = a ∧ cl x.2 = b ∧ colN G x.1 x.2 = 0)) +
      #(univ.filter (fun x : V × V => x.1 ≠ x.2 ∧ cl x.1 = a ∧ cl x.2 = b ∧ colN G x.1 x.2 = 1)) =
      #(univ.filter (fun x : V × V => x.1 ≠ x.2 ∧ cl x.1 = a ∧ cl x.2 = b)) := by
    rw [← card_filter_add_card_filter_not (s := univ.filter (fun x : V × V => x.1 ≠ x.2 ∧ cl x.1 = a ∧ cl x.2 = b))
      (p := fun x : V × V => colN G x.1 x.2 = 0)]
    congr 1
    · rw [filter_filter]; exact congrArg _ (filter_congr (fun x _ => by simp only [and_assoc]))
    · rw [filter_filter]
      exact congrArg _ (filter_congr (fun x _ => by
        rcases colN_cases G x.1 x.2 with h | h <;> simp [h]))
  have hszA : #(univ.filter (fun v => cl v = a)) = p.h a := by exact_mod_cast F.hsz a ha
  have hszB : #(univ.filter (fun v => cl v = b)) = p.h b := by exact_mod_cast F.hsz b hb
  rw [← Nat.cast_add, split, hc, hszA, hszB]
  rfl

omit [Cell] [LinearOrder V] in
theorem red_pairs_card (cl : V → ℕ) (a b : ℕ) :
    (#(univ.filter (fun x : V × V => x.1 ≠ x.2 ∧ cl x.1 = a ∧ cl x.2 = b ∧ colN G x.1 x.2 = 1)) : ℤ) =
      ∑ u ∈ univ.filter (fun u => cl u = a), sCnt G cl u b := by
  rw [card_filter, Nat.cast_sum, Fintype.sum_prod_type, sum_filter]
  apply sum_congr rfl
  intro u _
  unfold sCnt
  rw [card_filter, Nat.cast_sum]
  split_ifs with hu
  · apply sum_congr rfl
    intro v _
    by_cases adj : G.Adj u v
    · have ne : u ≠ v := fun h => G.loopless.irrefl u (h ▸ adj)
      by_cases hv : cl v = b <;> simp [colN, adj, ne, hu, hv]
    · simp [colN, adj]
  · apply sum_eq_zero
    intro v _
    simp [hu]

theorem row_red {p : Prof} {cl : V → ℕ} (F : Fits G p cl) {a b : ℕ} (hb : b < p.k)
    (hlen : (p.states a).length ≤ 1000000) :
    rowVal G p cl (p.row (.red a b)) = (p.row (.red a b)).2 := by
  have hk := F.hk
  simp only [rowVal, Prof.row, List.map_append, List.sum_append]
  rw [sPart G F hlen (fun s => ((s.getD b 0 : ℕ) : ℤ)), pPartE G F (by omega) (by decide) (fun _ => -1)]
  rw [sum_congr rfl (fun u _ => stOf_getD G cl p.k u hb), ← red_pairs_card G cl a b]
  simp only [sum_const, nsmul_eq_mul, mul_neg, mul_one]
  ring

omit [Cell] in
theorem sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (φ : β → ℤ) :
    ((l.flatMap f).map φ).sum = (l.map (fun b => ((f b).map φ).sum)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons]

omit [LinearOrder V] in
/-- Pointwise: the row deficit of `u` splits over the class and colour of the partner. -/
theorem tdef_split (cl : V → ℕ) (k : ℕ) (hcl : ∀ v, cl v < k) (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) (u v : V) :
    tdef G u v = ∑ b ∈ range k, ((if u ≠ v ∧ cl v = b ∧ colN G u v = 0 then (tN G u v : ℤ) else 0) +
      (if u ≠ v ∧ cl v = b ∧ colN G u v = 1 then (tN G u v : ℤ) else 0)) := by
  by_cases h : u = v
  · subst v; simp [tdef, ar_self, ab_self]
  rw [sum_add_distrib]
  have e1 : ∀ e, ∑ b ∈ range k, (if u ≠ v ∧ cl v = b ∧ colN G u v = e then (tN G u v : ℤ) else 0) =
      if colN G u v = e then (tN G u v : ℤ) else 0 := by
    intro e
    rw [sum_eq_single (cl v)]
    · simp [h]
    · intro b _ hb; rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]; rintro ⟨_, h2, _⟩; exact hb h2.symm
    · intro hn; exact absurd (mem_range.mpr (hcl v)) hn
  rw [e1 0, e1 1, tN_cast G red blue]
  rcases colN_cases G u v with c | c <;> simp [c]

theorem row_rho {p : Prof} {cl : V → ℕ} (F : Fits G p cl) {a : ℕ} (hlen : (p.states a).length ≤ 1000000) :
    rowVal G p cl (p.row (.rho a)) = (p.row (.rho a)).2 := by
  have hk := F.hk
  simp only [rowVal, Prof.row, List.map_append, List.sum_append]
  rw [sPart G F hlen (fun s => p.rho a s), sum_map_flatMap, list_range_sum]
  have inner : ∀ b ∈ range p.k, ((Prof.bits.flatMap (fun e => (p.tvals a b e).map
      (fun t => (keyP a b e t, -(t : ℤ))))).map (fun kc => kc.2 * cnt G p cl kc.1)).sum =
      -(∑ u, ∑ v, ((if u ≠ v ∧ cl u = a ∧ cl v = b ∧ colN G u v = 0 then (tN G u v : ℤ) else 0) +
        (if u ≠ v ∧ cl u = a ∧ cl v = b ∧ colN G u v = 1 then (tN G u v : ℤ) else 0))) := by
    intro b hb
    have hb' : b < 16 := by have := mem_range.mp hb; omega
    simp only [Prof.bits, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      List.sum_append]
    rw [pPartE G F hb' (by decide) (fun t => -(t : ℤ)), pPartE G F hb' (by decide) (fun t => -(t : ℤ))]
    rw [sum_filter, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [← sum_add_distrib, ← sum_neg_distrib]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    split_ifs <;> simp_all
  rw [sum_congr rfl inner, sum_neg_distrib]
  have lhs : ∑ u ∈ univ.filter (fun u => cl u = a), p.rho a (stOf G cl p.k u) =
      ∑ u, ∑ v, if cl u = a then tdef G u v else 0 := by
    rw [sum_filter]
    apply sum_congr rfl; intro u _
    split_ifs with hu
    · rw [← hu, ← rhoAct_eq_prof G p cl F.hcl F.hsz F.hdeg F.hN u, rhoAct]
    · simp
  rw [lhs]
  rw [add_neg_eq_zero, sum_comm (s := range p.k)]
  apply sum_congr rfl; intro u _
  rw [sum_comm (s := range p.k)]
  apply sum_congr rfl; intro v _
  rw [tdef_split G cl p.k F.hcl F.red F.blue u v]
  split_ifs with hu
  · apply sum_congr rfl; intro b _; simp [hu]
  · symm; apply sum_eq_zero; intro b _; simp [hu]

end LeapsInBounds.Proofs.BookRamseyGen
