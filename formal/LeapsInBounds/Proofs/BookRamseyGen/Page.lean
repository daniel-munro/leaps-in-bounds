module

public import LeapsInBounds.Proofs.BookRamseyGen.Wedge

/-!
# R(B_m, B_n) <= N, generic cell: soundness of the `page` rows

Over an ordered pair `(u, v)` the third vertices `w` with colours `(e1, e2)` to `(u, v)` number `cR`, `cB`, `RB`
or `BR` (the pair identity), and summed over the pairs they are the ordered triples of that pattern.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The page count of a pair selected by `(e1, e2)`, as in `Prof.row (.page ..)`. -/
def selPage (e1 e2 : ℕ) (c : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  if e1 = 1 ∧ e2 = 1 then c.1 else if e1 = 0 ∧ e2 = 0 then c.2.1 else if e1 = 1 then c.2.2.1 else c.2.2.2

omit [Cell] [LinearOrder V] in
theorem page_point {u v : V} (ne : u ≠ v) {e1 e2 : ℕ} (h1 : e1 < 2) (h2 : e2 < 2) :
    selPage e1 e2 (cRR G u v, cBB G u v, cRB G u v, cBR G u v) =
      ∑ w, if u ≠ w ∧ v ≠ w ∧ colN G u w = e1 ∧ colN G v w = e2 then 1 else 0 := by
  have point : ∀ w, (if u ≠ w ∧ v ≠ w ∧ colN G u w = e1 ∧ colN G v w = e2 then (1 : ℤ) else 0) =
      (if e1 = 1 then ar G u w else ab G u w) * (if e2 = 1 then ar G v w else ab G v w) := by
    intro w
    by_cases hu : w = u
    · subst w; simp [ar_self, ab_self]
    by_cases hv : w = v
    · subst w; simp [ar_self, ab_self, ne]
    have hu' : u ≠ w := Ne.symm hu
    have hv' : v ≠ w := Ne.symm hv
    rcases (by omega : e1 = 0 ∨ e1 = 1) with rfl | rfl <;> rcases (by omega : e2 = 0 ∨ e2 = 1) with rfl | rfl <;>
      by_cases a1 : G.Adj u w <;> by_cases a2 : G.Adj v w <;> simp [colN, ar, ab, a1, a2, hu, hv, hu', hv']
  rw [sum_congr rfl (fun w _ => point w)]
  unfold selPage cRR cBB cRB cBR
  rcases (by omega : e1 = 0 ∨ e1 = 1) with rfl | rfl <;> rcases (by omega : e2 = 0 ∨ e2 = 1) with rfl | rfl <;>
    simp

omit [Cell] in
theorem sum_filter_list {α : Type*} (l : List α) (P : α → Bool) (f : α → ℤ) (h : ∀ c ∈ l, P c = false → f c = 0) :
    ((l.filter P).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    by_cases hp : P x = true
    · simp [hp, ih']
    · have := h x (List.mem_cons_self) (by simpa using hp)
      simp [hp, ih', this]

omit [LinearOrder V] in
theorem NY_zero {p : Prof} {cl : V → ℕ} (F : Fits G p cl) {a b c e1 e2 e3 : ℕ} (ha : a < p.k) (hb : b < p.k)
    (hc : c < p.k) (h : p.triOk a b c = false) : NY G cl a b c e1 e2 e3 = 0 := by
  have le : NY G cl a b c e1 e2 e3 ≤ #(univ.filter (fun x : V × V × V => x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧
      x.2.1 ≠ x.2.2 ∧ cl x.1 = a ∧ cl x.2.1 = b ∧ cl x.2.2 = c)) := by
    unfold NY; apply card_le_card; intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩
  have hszA : #(univ.filter (fun v => cl v = a)) = p.h a := by exact_mod_cast F.hsz a ha
  have hszB : #(univ.filter (fun v => cl v = b)) = p.h b := by exact_mod_cast F.hsz b hb
  have hszC : #(univ.filter (fun v => cl v = c)) = p.h c := by exact_mod_cast F.hsz c hc
  rw [triples_card, hszA, hszB, hszC] at le
  unfold Prof.triOk Prof.bound at h
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at h
  have z : p.h a * (p.h b - (if b = a then 1 else 0)) *
      (p.h c - (if c = a then 1 else 0) - (if c = b then 1 else 0)) = 0 := by
    rcases h with (h | h) | h
    · have : p.h a = 0 := by omega
      simp [this]
    · have : p.h b - (if b = a then 1 else 0) = 0 := by omega
      simp [this]
    · have : p.h c - (if c = a then 1 else 0) - (if c = b then 1 else 0) = 0 := by omega
      simp [this]
  omega

omit [LinearOrder V] in
theorem row_page {p : Prof} {cl : V → ℕ} (F : Fits G p cl) {a b e e1 e2 : ℕ} (ha : a < p.k) (hb : b < p.k)
    (he : e < 2) (h1 : e1 < 2) (h2 : e2 < 2) :
    rowVal G p cl (p.row (.page a b e e1 e2)) = (p.row (.page a b e e1 e2)).2 := by
  have hk := F.hk
  have P := pPartE G F (a := a) (by omega : b < 16) he (fun t => selPage e1 e2 (p.counts a b e t))
  simp only [selPage] at P
  simp only [rowVal, Prof.row, List.map_append, List.sum_append]
  rw [P]
  -- the pair part: page counts of actual pairs
  have pairs : ∑ x ∈ univ.filter (fun x : V × V => x.1 ≠ x.2 ∧ cl x.1 = a ∧ cl x.2 = b ∧ colN G x.1 x.2 = e),
      (if e1 = 1 ∧ e2 = 1 then (p.counts a b e (tN G x.1 x.2)).1 else if e1 = 0 ∧ e2 = 0 then
        (p.counts a b e (tN G x.1 x.2)).2.1 else if e1 = 1 then (p.counts a b e (tN G x.1 x.2)).2.2.1
        else (p.counts a b e (tN G x.1 x.2)).2.2.2) =
      ∑ u, ∑ v, ∑ w, if (u ≠ v ∧ cl u = a ∧ cl v = b ∧ colN G u v = e) ∧
        (u ≠ w ∧ v ≠ w ∧ colN G u w = e1 ∧ colN G v w = e2) then 1 else 0 := by
    rw [sum_filter, Fintype.sum_prod_type]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    by_cases hx : u ≠ v ∧ cl u = a ∧ cl v = b ∧ colN G u v = e
    · rw [ite_eq_left hx]
      obtain ⟨ne, hu, hv, hc⟩ := hx
      have ce := counts_eq G p cl F.hdeg F.hN ne (tN G u v) (tN_cast G F.red F.blue u v)
      rw [show (if G.Adj u v then 1 else 0) = colN G u v from rfl, hu, hv, hc] at ce
      simp only
      rw [ce]
      have pp := page_point G ne h1 h2
      unfold selPage at pp
      rw [pp]
      apply sum_congr rfl; intro w _
      simp [ne, hu, hv, hc]
    · rw [ite_eq_right hx]
      symm; apply sum_eq_zero; intro w _
      rw [ite_eq_right]; exact fun h => hx h.1
  rw [pairs]
  -- the triple part
  rw [List.map_map, sum_filter_list _ _ _ (fun c hc hn => by
    simp only [Function.comp]
    rw [cnt_keyY G p cl (by omega : b < 16) (by have := List.mem_range.mp hc; omega) he h1 h2,
      NY_zero G F ha hb (List.mem_range.mp hc) hn]
    simp)]
  rw [list_range_sum]
  simp only [Function.comp, neg_one_mul, sum_neg_distrib]
  rw [show ∑ c ∈ range p.k, cnt G p cl (keyY a b c e e1 e2) = ∑ c ∈ range p.k, (NY G cl a b c e e1 e2 : ℤ) from
    sum_congr rfl (fun c hc => cnt_keyY G p cl (by omega) (by have := mem_range.mp hc; omega) he h1 h2)]
  simp only [NY_cast]
  rw [← sub_eq_add_neg, sub_eq_zero]
  conv_rhs => rw [sum_comm, Fintype.sum_prod_type]
  apply sum_congr rfl; intro u _
  conv_rhs => rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro v _
  apply sum_congr rfl; intro w _
  symm
  rw [sum_eq_single (cl w)]
  · by_cases hu : cl u = a <;> by_cases hv : cl v = b <;> by_cases n1 : u = v <;> by_cases n2 : u = w <;>
      by_cases n3 : v = w <;> simp [hu, hv, n1, n2, n3]
  · intro c _ hc; rw [ite_eq_right]; rintro ⟨⟨_, _, _, _, _, h⟩, _⟩; exact hc h.symm
  · intro hn; exact absurd (mem_range.mpr (F.hcl w)) hn

end LeapsInBounds.Proofs.BookRamseyGen
