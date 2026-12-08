module

public import LeapsInBounds.Proofs.BookRamseyGen.RowsB

/-!
# R(B_m, B_n) <= N, generic cell: soundness of the `wedge` rows

At a centre `u` of class `a`, the wedges with ends `v ∈ b` (colour `e1` to `u`) and `w ∈ c` (colour `e2`),
`v ≠ w`, number `q₁ (q₂ - δ)`, where `q` counts neighbours of a kind and `δ = [b = c ∧ e1 = e2]`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Indicator: `v` is a neighbour of kind `(b, e)` of `u`. -/
def kindI (cl : V → ℕ) (u : V) (b e : ℕ) (v : V) : ℤ := if u ≠ v ∧ cl v = b ∧ colN G u v = e then 1 else 0

omit [LinearOrder V] in
theorem q_eq {p : Prof} {cl : V → ℕ} (F : Fits G p cl) (u : V) {b e : ℕ} (hb : b < p.k) (he : e < 2) :
    p.q (cl u) (stOf G cl p.k u) b e = ∑ v, kindI G cl u b e v := by
  unfold Prof.q
  rw [stOf_getD G cl p.k u hb]
  have hsC := card_class_erase cl b u
  have hszB : #(univ.filter (fun v => cl v = b)) = p.h b := by exact_mod_cast F.hsz b hb
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · rw [ite_eq_right (by decide)]
    unfold Prof.bound
    rw [← hszB, show (if b = cl u then 1 else 0) = (if cl u = b then 1 else 0) from by
      simp only [@eq_comm _ b (cl u)], ← hsC]
    unfold sCnt kindI
    rw [card_filter, card_filter, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro v _
    by_cases adj : G.Adj u v
    · have ne : v ≠ u := fun h => G.loopless.irrefl u (h ▸ adj)
      have ne' : u ≠ v := Ne.symm ne
      by_cases hv : cl v = b <;> simp [colN, adj, ne, ne', hv]
    · by_cases hv : cl v = b <;> by_cases ne : u = v
      · subst ne; simp [colN, hv]
      · simp [colN, adj, ne, Ne.symm ne, hv]
      · subst ne; simp [colN, hv]
      · simp [colN, adj, ne, Ne.symm ne, hv]
  · rw [ite_eq_left rfl]
    unfold sCnt kindI
    rw [card_filter, Nat.cast_sum]
    apply sum_congr rfl; intro v _
    by_cases adj : G.Adj u v
    · have ne : v ≠ u := fun h => G.loopless.irrefl u (h ▸ adj)
      have ne' : u ≠ v := Ne.symm ne
      by_cases hv : cl v = b <;> simp [colN, adj, ne', hv]
    · simp [colN, adj]

omit [Cell] [LinearOrder V] in
/-- `δ q₁` is the diagonal sum of `I₁ I₂`. -/
theorem diag_kind (cl : V → ℕ) (u : V) (b e1 c e2 : ℕ) :
    (if b = c ∧ e1 = e2 then (1 : ℤ) else 0) * ∑ v, kindI G cl u b e1 v =
      ∑ v, kindI G cl u b e1 v * kindI G cl u c e2 v := by
  rw [mul_sum]
  apply sum_congr rfl; intro v _
  unfold kindI
  by_cases h : b = c ∧ e1 = e2
  · obtain ⟨rfl, rfl⟩ := h; rw [ite_eq_left ⟨rfl, rfl⟩]; split_ifs <;> simp
  · rw [ite_eq_right h]
    split_ifs with h1 h2 <;> simp
    exact h ⟨h1.2.1 ▸ h2.2.1, h1.2.2 ▸ h2.2.2⟩

omit [LinearOrder V] in
theorem wedge_point {p : Prof} {cl : V → ℕ} (F : Fits G p cl) (u : V) {b e1 c e2 : ℕ} (hb : b < p.k)
    (hc : c < p.k) (h1 : e1 < 2) (h2 : e2 < 2) :
    p.q (cl u) (stOf G cl p.k u) b e1 * (p.q (cl u) (stOf G cl p.k u) c e2 - (if b = c ∧ e1 = e2 then 1 else 0)) =
      ∑ v, ∑ w, if v ≠ w then kindI G cl u b e1 v * kindI G cl u c e2 w else 0 := by
  rw [q_eq G F u hb h1, q_eq G F u hc h2, mul_sub, mul_comm (∑ v, kindI G cl u b e1 v) (if b = c ∧ e1 = e2 then (1 : ℤ) else 0), diag_kind,
    sum_mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl; intro v _
  have e : ∀ w, (if v ≠ w then kindI G cl u b e1 v * kindI G cl u c e2 w else 0) =
      kindI G cl u b e1 v * kindI G cl u c e2 w - (if v = w then kindI G cl u b e1 v * kindI G cl u c e2 w else 0) := by
    intro w; by_cases h : v = w <;> simp [h]
  rw [sum_congr rfl (fun w _ => e w), sum_sub_distrib, sum_ite_eq]
  simp

theorem row_wedge {p : Prof} {cl : V → ℕ} (F : Fits G p cl) {a b e1 c e2 : ℕ} (hb : b < p.k) (hc : c < p.k)
    (h1 : e1 < 2) (h2 : e2 < 2) (hlen : (p.states a).length ≤ 1000000) :
    rowVal G p cl (p.row (.wedge a b e1 c e2)) = (p.row (.wedge a b e1 c e2)).2 := by
  have hk := F.hk
  simp only [rowVal, Prof.row, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  rw [sPart G F hlen (fun s => p.q a s b e1 * (p.q a s c e2 - (if b = c ∧ e1 = e2 then 1 else 0)))]
  rw [cnt_keyY G p cl (by omega) (by omega) h1 h2 (by decide), cnt_keyY G p cl (by omega) (by omega) h1 h2 (by decide)]
  have lhs : ∑ u ∈ univ.filter (fun u => cl u = a),
      p.q a (stOf G cl p.k u) b e1 * (p.q a (stOf G cl p.k u) c e2 - (if b = c ∧ e1 = e2 then 1 else 0)) =
      ∑ u, ∑ v, ∑ w, if cl u = a then (if v ≠ w then kindI G cl u b e1 v * kindI G cl u c e2 w else 0) else 0 := by
    rw [sum_filter]
    apply sum_congr rfl; intro u _
    by_cases hu : cl u = a
    · have hw := wedge_point G F u hb hc h1 h2
      rw [hu] at hw
      rw [ite_eq_left hu, hw]
      simp only [hu, ite_true]
    · rw [ite_eq_right hu]
      simp only [hu, ite_false, sum_const_zero]
  rw [lhs, NY_cast, NY_cast, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [neg_one_mul, neg_one_mul, show ∀ (L A B : ℤ), (L + (-A + -B) = 0) = (L = A + B) from
    fun L A B => propext ⟨fun h => by linarith, fun h => by linarith⟩]
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro u _
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro v _
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro w _
  unfold kindI
  rcases colN_cases G v w with c3 | c3 <;> simp only [c3] <;> split_ifs <;> simp_all

end LeapsInBounds.Proofs.BookRamseyGen
