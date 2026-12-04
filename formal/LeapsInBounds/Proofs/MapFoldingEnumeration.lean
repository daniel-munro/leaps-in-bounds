module

public import LeapsInBounds.Statements.Folding
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.GetD
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Counting stack orders of rectangular maps

Read the height at each cell in row-major order. A rule tests two creases
on one edge. A search branch assigns distinct heights and checks each rule
at the step where its last cell is assigned.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingEnumeration

open Folding
def crossb (a b c d : ℕ) : Bool :=
  (min a b < min c d && min c d < max a b && max a b < max c d) ||
    (min c d < min a b && min a b < max c d && max c d < max a b)

private theorem crossb_iff {a b c d : ℕ} : crossb a b c d = true ↔ Cross a b c d := by
  simp only [crossb, Cross, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

structure Rule where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def Rule.last (r : Rule) : ℕ := max (max r.a r.b) (max r.c r.d)

def Rule.ok (r : Rule) (l : List ℕ) : Bool :=
  !crossb (l.getD r.a 0) (l.getD r.b 0) (l.getD r.c 0) (l.getD r.d 0)

private theorem Rule.ok_iff (r : Rule) (l : List ℕ) :
    r.ok l = true ↔ ¬ Cross (l.getD r.a 0) (l.getD r.b 0) (l.getD r.c 0) (l.getD r.d 0) := by
  simp [Rule.ok, ← crossb_iff]

private theorem Rule.ok_append (r : Rule) (l s : List ℕ) (h : r.last < l.length) :
    r.ok (l ++ s) = r.ok l := by
  simp only [Rule.last, max_lt_iff] at h
  simp only [Rule.ok, List.getD_append _ _ _ _ h.1.1, List.getD_append _ _ _ _ h.1.2,
    List.getD_append _ _ _ _ h.2.1, List.getD_append _ _ _ _ h.2.2]

abbrev Cell (m n : ℕ) := Fin m × Fin n

def cellId {m n : ℕ} (x : Cell m n) : ℕ := (finProdFinEquiv x).val

structure Crease (m n : ℕ) where
  first : Cell m n
  second : Cell m n
  side : ℕ

def rowCrease {m n : ℕ} (i : ℕ) (hi : i + 1 < m) (j : Fin n) : Crease m n :=
  ⟨(⟨i, by omega⟩, j), (⟨i+1, hi⟩, j), i % 2⟩

def colCrease {m n : ℕ} (i : Fin m) (j : ℕ) (hj : j + 1 < n) : Crease m n :=
  ⟨(i, ⟨j, by omega⟩), (i, ⟨j+1, hj⟩), 2 + j % 2⟩

def rows (m n : ℕ) : List (Crease m n) :=
  (List.finRange (m-1)).flatMap fun i => (List.finRange n).map fun j =>
    rowCrease i.val (by have := i.isLt; omega) j

def cols (m n : ℕ) : List (Crease m n) :=
  (List.finRange m).flatMap fun i => (List.finRange (n-1)).map fun j =>
    colCrease i j.val (by have := j.isLt; omega)

private theorem row_mem {m n i : ℕ} (hi : i + 1 < m) (j : Fin n) :
    rowCrease i hi j ∈ rows m n := by
  simp only [rows, List.mem_flatMap, List.mem_map]
  exact ⟨⟨i, by omega⟩, List.mem_finRange _, j, List.mem_finRange _, rfl⟩

private theorem col_mem {m n j : ℕ} (i : Fin m) (hj : j + 1 < n) :
    colCrease i j hj ∈ cols m n := by
  simp only [cols, List.mem_flatMap, List.mem_map]
  exact ⟨i, List.mem_finRange _, ⟨j, by omega⟩, List.mem_finRange _, rfl⟩

def creaseRule {m n : ℕ} (e f : Crease m n) : Rule :=
  ⟨cellId e.first, cellId e.second, cellId f.first, cellId f.second⟩

def rules (m n : ℕ) : List Rule :=
  let edges := rows m n ++ cols m n
  edges.flatMap fun e =>
    ((edges.filter fun f => f.side == e.side && cellId f.second < cellId e.second).map
      (creaseRule e))

private theorem mem_rules {m n : ℕ} {r : Rule} :
    r ∈ rules m n ↔
      ∃ e ∈ rows m n ++ cols m n, ∃ f ∈ rows m n ++ cols m n,
        f.side = e.side ∧ cellId f.second < cellId e.second ∧ creaseRule e f = r := by
  simp only [rules, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, f, ⟨hf, hs, hlt⟩, rfl⟩
    exact ⟨e, he, f, hf, hs, hlt, rfl⟩
  · rintro ⟨e, he, f, hf, hs, hlt, rfl⟩
    exact ⟨e, he, f, ⟨hf, hs, hlt⟩, rfl⟩

private theorem rules_lt {m n : ℕ} {r : Rule} (hr : r ∈ rules m n) :
    r.last < m * n := by
  obtain ⟨e, _, f, _, _, _, rfl⟩ := mem_rules.mp hr
  simp only [Rule.last, creaseRule, max_lt_iff]
  exact ⟨⟨(finProdFinEquiv e.first).isLt, (finProdFinEquiv e.second).isLt⟩,
    ⟨(finProdFinEquiv f.first).isLt, (finProdFinEquiv f.second).isLt⟩⟩

private def levels {m n : ℕ} (l : Cell m n ≃ Fin (m*n)) : List ℕ :=
  List.ofFn fun i => (l (finProdFinEquiv.symm i)).val

private theorem levels_get {m n : ℕ} (l : Cell m n ≃ Fin (m*n)) (x : Cell m n) :
    (levels l).getD (cellId x) 0 = (l x).val := by
  change (List.ofFn fun i => (l (finProdFinEquiv.symm i)).val).getD
    (finProdFinEquiv x).val 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (finProdFinEquiv x).isLt]
  change (l (finProdFinEquiv.symm (finProdFinEquiv x))).val = _
  rw [Equiv.symm_apply_apply]

private theorem levels_injective {m n : ℕ} :
    Function.Injective (levels (m := m) (n := n)) := by
  intro l k h
  apply Equiv.ext
  intro x
  apply Fin.ext
  rw [← levels_get l, h, levels_get]

private theorem levels_nodup {m n : ℕ} (l : Cell m n ≃ Fin (m*n)) :
    (levels l).Nodup :=
  List.nodup_ofFn.mpr (Fin.val_injective.comp (l.injective.comp finProdFinEquiv.symm.injective))

private theorem levels_bound {m n v : ℕ} {l : Cell m n ≃ Fin (m*n)}
    (hv : v ∈ levels l) : v < m*n := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
  exact (l (finProdFinEquiv.symm i)).isLt

private theorem crease_rule_iff {m n : ℕ} (l : Cell m n ≃ Fin (m*n)) (e f : Crease m n) :
    (creaseRule e f).ok (levels l) = true ↔ ¬ Cross (l e.first) (l e.second) (l f.first) (l f.second) := by
  rw [Rule.ok_iff]
  simp only [creaseRule, levels_get]

private theorem cross_swap (a b c d : ℕ) : Cross a b c d ↔ Cross c d a b := by
  simp [Cross, or_comm]

private theorem cross_same_second (a b c : ℕ) : ¬ Cross a b c b := by
  unfold Cross
  omega

private theorem same_side_noncross {m n : ℕ} {l : Cell m n ≃ Fin (m*n)}
    (h : ∀ r ∈ rules m n, r.ok (levels l) = true) {e f : Crease m n}
    (he : e ∈ rows m n ++ cols m n) (hf : f ∈ rows m n ++ cols m n) (hs : e.side = f.side) :
    ¬ Cross (l e.first) (l e.second) (l f.first) (l f.second) := by
  rcases lt_trichotomy (cellId f.second) (cellId e.second) with hlt | heq | hgt
  · exact (crease_rule_iff l e f).mp (h _ (mem_rules.mpr ⟨e, he, f, hf, hs.symm, hlt, rfl⟩))
  · have hsecond : f.second = e.second := finProdFinEquiv.injective (Fin.ext (by simpa only [cellId] using heq))
    rw [hsecond]
    exact cross_same_second _ _ _
  · rw [cross_swap]
    exact (crease_rule_iff l f e).mp (h _ (mem_rules.mpr ⟨f, hf, e, he, hs, hgt, rfl⟩))

private theorem folding_iff {m n : ℕ} (l : Cell m n ≃ Fin (m*n)) :
    IsFolding l ↔ ∀ r ∈ rules m n, r.ok (levels l) = true := by
  constructor
  · intro h r hr
    obtain ⟨e, he, f, hf, hs, _, rfl⟩ := mem_rules.mp hr
    apply (crease_rule_iff l e f).mpr
    simp only [List.mem_append, rows, cols, List.mem_flatMap, List.mem_map] at he hf
    rcases he with ⟨i, _, j, _, rfl⟩ | ⟨i, _, j, _, rfl⟩ <;>
      rcases hf with ⟨k, _, t, _, rfl⟩ | ⟨k, _, t, _, rfl⟩
    · exact h.1 _ _ _ _ rfl rfl rfl rfl hs.symm
    · simp only [rowCrease, colCrease] at hs
      omega
    · simp only [rowCrease, colCrease] at hs
      omega
    · exact h.2 _ _ _ _ rfl rfl rfl rfl (by
        change j.val % 2 = t.val % 2
        exact Nat.add_left_cancel hs.symm)
  · intro h
    constructor
    · intro a b c d hab hcol hcd hcol' hs
      have hb : a.1.val + 1 < m := hab ▸ b.1.isLt
      have hd : c.1.val + 1 < m := hcd ▸ d.1.isLt
      have hcross := same_side_noncross h
        (List.mem_append_left _ (row_mem hb a.2)) (List.mem_append_left _ (row_mem hd c.2)) hs
      have hb' : (rowCrease a.1.val hb a.2).second = b :=
        Prod.ext (Fin.ext hab.symm) hcol.symm
      have hd' : (rowCrease c.1.val hd c.2).second = d :=
        Prod.ext (Fin.ext hcd.symm) hcol'.symm
      have ha' : (rowCrease a.1.val hb a.2).first = a := rfl
      have hc' : (rowCrease c.1.val hd c.2).first = c := rfl
      simpa only [ha', hb', hc', hd'] using hcross
    · intro a b c d hab hrow hcd hrow' hs
      have hb : a.2.val + 1 < n := hab ▸ b.2.isLt
      have hd : c.2.val + 1 < n := hcd ▸ d.2.isLt
      have hcross := same_side_noncross h
        (List.mem_append_right _ (col_mem a.1 hb)) (List.mem_append_right _ (col_mem c.1 hd))
        (congrArg (2 + ·) hs)
      have hb' : (colCrease a.1 a.2.val hb).second = b :=
        Prod.ext hrow.symm (Fin.ext hab.symm)
      have hd' : (colCrease c.1 c.2.val hd).second = d :=
        Prod.ext hrow'.symm (Fin.ext hcd.symm)
      have ha' : (colCrease a.1 a.2.val hb).first = a := rfl
      have hc' : (colCrease c.1 c.2.val hd).first = c := rfl
      simpa only [ha', hb', hc', hd'] using hcross

private def Good (w : ℕ) (rs : List Rule) (p : List ℕ) : Prop :=
  p.Nodup ∧ (∀ x ∈ p, x < w) ∧ ∀ r ∈ rs, r.last < p.length → r.ok p = true

private theorem Good.prefix {w : ℕ} {rs : List Rule} {p s : List ℕ} (h : Good w rs (p ++ s)) :
    Good w rs p :=
  ⟨(List.nodup_append.mp h.1).1, fun x hx => h.2.1 x (List.mem_append_left _ hx),
    fun r hr hi => (r.ok_append p s hi) ▸ h.2.2 r hr (by simp; omega)⟩

def testsAt (rs : List Rule) (i : ℕ) : List Rule :=
  rs.filter fun r => r.last == i

private def choices (w : ℕ) (rs : List Rule) (p : List ℕ) : List ℕ :=
  let tests := testsAt rs p.length
  (List.range w).filter fun x => !p.contains x && tests.all fun r => r.ok (p ++ [x])

private theorem mem_choices {w x : ℕ} {rs : List Rule} {p : List ℕ} (hp : Good w rs p) :
    x ∈ choices w rs p ↔ Good w rs (p ++ [x]) := by
  simp only [choices, testsAt, List.mem_filter, List.mem_range, Bool.and_eq_true,
    List.contains_eq_mem, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hx, hfresh, htests⟩
    refine ⟨?_, ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨hp.1, by simp, ?_⟩
      intro a ha b hb he
      exact hfresh ((he.trans (List.mem_singleton.mp hb)) ▸ ha)
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hp.2.1 y hy
      · simpa using (List.mem_singleton.mp hy) ▸ hx
    · intro r hr hi
      by_cases he : r.last = p.length
      · exact htests r ⟨hr, he⟩
      · have hlt : r.last < p.length := by simp at hi; omega
        rw [r.ok_append p [x] hlt]
        exact hp.2.2 r hr hlt
  · intro h
    refine ⟨h.2.1 _ (by simp), ?_, ?_⟩
    · intro hm
      exact ((List.nodup_append.mp h.1).2.2 _ hm _ (by simp)) rfl
    · rintro r ⟨hr, he⟩
      exact h.2.2 r hr (by simp [he])

private def completions (w : ℕ) (rs : List Rule) : ℕ → List ℕ → List (List ℕ)
  | 0, p => [p]
  | k + 1, p => (choices w rs p).flatMap fun x => completions w rs k (p ++ [x])

private theorem mem_completions {w : ℕ} {rs : List Rule} {k : ℕ} {p l : List ℕ}
    (hp : Good w rs p) :
    l ∈ completions w rs k p ↔ ∃ s : List ℕ, s.length = k ∧ l = p ++ s ∧ Good w rs l := by
  induction k generalizing p with
  | zero =>
    simp only [completions, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      exact ⟨[], rfl, by simp, hp⟩
    · rintro ⟨s, rfl, h, _⟩
      simpa using h
  | succ k ih =>
    simp only [completions, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, hl⟩
      obtain ⟨s, hs, h, hg⟩ := (ih ((mem_choices hp).mp hx)).mp hl
      exact ⟨x :: s, by simp [hs], by simpa using h, hg⟩
    · rintro ⟨s, hs, rfl, hg⟩
      cases s with
      | nil => simp at hs
      | cons x s =>
        have he : (p ++ [x]) ++ s = p ++ x :: s := by simp
        have hnext : Good w rs (p ++ [x]) := Good.prefix (s := s) (he ▸ hg)
        exact ⟨x, (mem_choices hp).mpr hnext, (ih hnext).mpr
          ⟨s, Nat.succ.inj hs, he.symm, hg⟩⟩

private theorem completions_nodup {w : ℕ} {rs : List Rule} (k : ℕ) {p : List ℕ}
    (hp : Good w rs p) : (completions w rs k p).Nodup := by
  induction k generalizing p with
  | zero => simp [completions]
  | succ k ih =>
    rw [completions, List.nodup_flatMap]
    refine ⟨fun x hx => ih ((mem_choices hp).mp hx), ?_⟩
    have hchoices : (choices w rs p).Nodup := List.nodup_range.filter _
    apply List.Pairwise.imp_of_mem ?_ hchoices
    intro x y hx hy hxy
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro l hl hl'
    obtain ⟨s, _, hs, _⟩ := (mem_completions ((mem_choices hp).mp hx)).mp hl
    obtain ⟨t, _, ht, _⟩ := (mem_completions ((mem_choices hp).mp hy)).mp hl'
    apply hxy
    have he := List.append_cancel_left (by simpa using hs.symm.trans ht :
      p ++ x :: s = p ++ y :: t)
    exact (List.cons.inj he).1

private def completionCount (w : ℕ) (rs : List Rule) : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | k + 1, p =>
    ((choices w rs p).map fun x => completionCount w rs k (p ++ [x])).sum

private theorem length_completions (w : ℕ) (rs : List Rule) (k : ℕ) (p : List ℕ) :
    (completions w rs k p).length = completionCount w rs k p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp only [completions, completionCount, List.length_flatMap, ih]

private theorem empty_good (w : ℕ) (rs : List Rule) : Good w rs [] := by
  simp [Good]

private theorem good_levels {m n : ℕ} {l : Cell m n ≃ Fin (m*n)} (h : IsFolding l) :
    Good (m*n) (rules m n) (levels l) :=
  ⟨levels_nodup l, fun _ => levels_bound, fun r hr _ => (folding_iff l).mp h r hr⟩

private noncomputable def equivOfLevels {m n : ℕ} {l : List ℕ} (hlen : l.length = m*n)
    (h : Good (m*n) (rules m n) l) : Cell m n ≃ Fin (m*n) :=
  let f : Fin (m*n) → Fin (m*n) := fun i =>
    ⟨l[i.val]'(by simp [hlen]), h.2.1 _ (List.getElem_mem _)⟩
  have hf : Function.Injective f := by
    intro i j he
    apply Fin.ext
    have he' : l[i.val]'(by simp [hlen]) = l[j.val]'(by simp [hlen]) := congrArg Fin.val he
    have hk : (⟨i.val, by simp [hlen]⟩ : Fin l.length) = ⟨j.val, by simp [hlen]⟩ :=
      (List.nodup_iff_injective_get.mp h.1) he'
    exact congrArg (Fin.val : Fin l.length → ℕ) hk
  finProdFinEquiv.trans (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf))

private theorem equivOfLevels_spec {m n : ℕ} {l : List ℕ} (hlen : l.length = m*n)
    (h : Good (m*n) (rules m n) l) : levels (equivOfLevels hlen h) = l := by
  apply List.ext_getElem
  · simp [levels, hlen]
  · intro i hi hj
    rw [show (levels (equivOfLevels hlen h))[i] =
      ((equivOfLevels hlen h) (finProdFinEquiv.symm ⟨i, by simpa [hlen] using hj⟩)).val by
        simp only [levels, List.getElem_ofFn]]
    unfold equivOfLevels
    rw [Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl

/-- The kernel computation is the exact cardinality of the trusted subtype. -/
private theorem count_eq (m n : ℕ) :
    count m n = completionCount (m*n) (rules m n) (m*n) [] := by
  classical
  let L := completions (m*n) (rules m n) (m*n) []
  let S := L.toFinset
  let f : {l : Cell m n ≃ Fin (m*n) // IsFolding l} → S := fun l =>
    ⟨levels l.1, List.mem_toFinset.mpr ((mem_completions (empty_good _ _)).mpr
      ⟨levels l.1, List.length_ofFn, rfl, good_levels l.2⟩)⟩
  have hf : Function.Injective f :=
    fun _ _ he => Subtype.ext (levels_injective (congrArg Subtype.val he))
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨s, hlen, hl, hg⟩ :=
      (mem_completions (empty_good _ _)).mp (List.mem_toFinset.mp x.2)
    have hlen' : x.val.length = m*n := by simpa [hl]
    let l := equivOfLevels hlen' hg
    have he : levels l = x.val := equivOfLevels_spec hlen' hg
    have hfold : IsFolding l := (folding_iff l).mpr (fun r hr => by
      rw [he]
      exact hg.2.2 r hr (hlen' ▸ rules_lt hr))
    exact ⟨⟨l, hfold⟩, Subtype.ext he⟩
  calc
    count m n = Nat.card S := Nat.card_congr (Equiv.ofBijective f ⟨hf, hs⟩)
    _ = S.card := Nat.card_eq_finsetCard S
    _ = L.length := List.toFinset_card_of_nodup (completions_nodup _ (empty_good _ _))
    _ = _ := length_completions _ _ _ _

private def cut (w p x : ℕ) : ℕ := if p ≤ x then x - p else x + w - p

private theorem cut_lt {w p x : ℕ} (hp : p ≤ w) (hx : x < w) : cut w p x < w := by
  unfold cut
  split <;> omega

private theorem cut_inj {w p x y : ℕ} (hp : p ≤ w) (hx : x < w) (hy : y < w)
    (h : cut w p x = cut w p y) : x = y := by
  unfold cut at h
  split at h <;> split at h <;> omega

-- Cutting the cyclic order somewhere else preserves endpoint alternation.
private theorem cross_rev_l (a b c d : ℕ) : Cross a b c d ↔ Cross b a c d := by
  simp [Cross, Nat.min_comm a b, Nat.max_comm a b]

private theorem cross_rev_r (a b c d : ℕ) : Cross a b c d ↔ Cross a b d c := by
  simp [Cross, Nat.min_comm c d, Nat.max_comm c d]

private theorem pos_cross {w p a b c d : ℕ} (hp : p ≤ w) (hd : d < w)
    (hac : a < c) (hcb : c < b) (hbd : b < d) :
    Cross (cut w p a) (cut w p b) (cut w p c) (cut w p d) := by
  unfold cut Cross
  split <;> split <;> split <;> split <;> omega

private theorem cross_cut_forward {w p a b c d : ℕ} (hp : p ≤ w) (ha : a < w) (hb : b < w)
    (hc : c < w) (hd : d < w) (h : Cross a b c d) :
    Cross (cut w p a) (cut w p b) (cut w p c) (cut w p d) := by
  have main {a b c d : ℕ} (hlab : a ≤ b) (hlcd : c ≤ d)
      (hb : b < w) (hd : d < w) (h : Cross a b c d) :
      Cross (cut w p a) (cut w p b) (cut w p c) (cut w p d) := by
    simp only [Cross, Nat.min_eq_left hlab, Nat.max_eq_right hlab,
      Nat.min_eq_left hlcd, Nat.max_eq_right hlcd] at h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact pos_cross hp hd h1 h2 h3
    · rw [cross_swap]
      exact pos_cross hp hb h1 h2 h3
  rcases Nat.le_total a b with hab | hba <;> rcases Nat.le_total c d with hcd | hdc
  · exact main hab hcd hb hd h
  · rw [cross_rev_r] at h ⊢
    exact main hab hdc hb hc h
  · rw [cross_rev_l] at h ⊢
    exact main hba hcd ha hd h
  · rw [cross_rev_l, cross_rev_r] at h ⊢
    exact main hba hdc ha hc h

private theorem cut_inv {w p x : ℕ} (hp : p ≤ w) (hx : x < w) :
    cut w (w - p) (cut w p x) = x := by
  unfold cut
  split <;> split <;> omega

private theorem cross_cut {w p a b c d : ℕ} (hp : p ≤ w) (ha : a < w) (hb : b < w)
    (hc : c < w) (hd : d < w) :
    Cross (cut w p a) (cut w p b) (cut w p c) (cut w p d) ↔ Cross a b c d := by
  refine ⟨fun h => ?_, cross_cut_forward hp ha hb hc hd⟩
  have hh := cross_cut_forward (Nat.sub_le w p) (cut_lt hp ha)
    (cut_lt hp hb) (cut_lt hp hc) (cut_lt hp hd) h
  simpa only [cut_inv hp ha, cut_inv hp hb, cut_inv hp hc, cut_inv hp hd] using hh

private theorem getD_map_cut (w p : ℕ) (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    (l.map (cut w p)).getD i 0 = cut w p (l.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem Good.cut_map {w p : ℕ} {rs : List Rule} {l : List ℕ}
    (h : Good w rs l) (hp : p ≤ w) : Good w rs (l.map (cut w p)) := by
  refine ⟨h.1.map_on (fun x hx y hy he => cut_inj hp (h.2.1 x hx) (h.2.1 y hy) he), ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact cut_lt hp (h.2.1 x hx)
  · intro r hr hi
    rw [List.length_map] at hi
    have hbefore := hi
    simp only [Rule.last, max_lt_iff] at hi
    have hget (i : ℕ) (hi' : i < l.length) : l.getD i 0 < w := by
      rw [List.getD_eq_getElem _ _ hi']
      exact h.2.1 _ (List.getElem_mem hi')
    rw [Rule.ok_iff, getD_map_cut w p l hi.1.1, getD_map_cut w p l hi.1.2,
      getD_map_cut w p l hi.2.1, getD_map_cut w p l hi.2.2,
      cross_cut hp (hget _ hi.1.1) (hget _ hi.1.2) (hget _ hi.2.1) (hget _ hi.2.2)]
    exact (r.ok_iff l).mp (h.2.2 r hr hbefore)

private theorem rules_pos {m n : ℕ} {r : Rule} (hr : r ∈ rules m n) : 0 < r.last := by
  obtain ⟨e, _, f, _, _, hlt, rfl⟩ := mem_rules.mp hr
  simp only [Rule.last, creaseRule]
  omega

private theorem first_choices (m n : ℕ) : choices (m*n) (rules m n) [] = List.range (m*n) := by
  unfold choices testsAt
  apply List.filter_eq_self.mpr
  intro x _
  simp only [List.contains_nil, Bool.not_false, Bool.true_and, List.all_eq_true, List.mem_filter,
    List.length_nil, beq_iff_eq]
  intro r hr
  exact (Nat.ne_of_gt (rules_pos hr.1) hr.2).elim

private theorem good_single {w x : ℕ} {rs : List Rule}
    (hr : ∀ r ∈ rs, 0 < r.last) (hx : x < w) : Good w rs [x] := by
  simp only [Good, List.nodup_singleton, List.mem_singleton, forall_eq, true_and,
    List.length_singleton, Nat.lt_one_iff]
  exact ⟨hx, fun r h h0 => (Nat.ne_of_gt (hr r h) h0).elim⟩

private theorem card_completions (w : ℕ) (rs : List Rule) (k : ℕ) {p : List ℕ}
    (hp : Good w rs p) :
    Nat.card ((completions w rs k p).toFinset : Finset (List ℕ)) = completionCount w rs k p := by
  rw [Nat.card_eq_finsetCard, List.toFinset_card_of_nodup (completions_nodup k hp), length_completions]

private theorem count_single_le_of_cut {w k p a : ℕ} {rs : List Rule}
    (hr : ∀ r ∈ rs, 0 < r.last) (hp : p ≤ w) (ha : a < w) :
    completionCount w rs k [a] ≤ completionCount w rs k [cut w p a] := by
  rw [← card_completions w rs k (good_single hr ha),
    ← card_completions w rs k (good_single hr (cut_lt hp ha))]
  let A := (completions w rs k [a]).toFinset
  let B := (completions w rs k [cut w p a]).toFinset
  let f : A → B := fun l =>
    ⟨l.val.map (cut w p), by
      obtain ⟨s, hlen, hls, hg⟩ :=
        (mem_completions (good_single hr ha)).mp (List.mem_toFinset.mp l.2)
      exact List.mem_toFinset.mpr ((mem_completions (good_single hr (cut_lt hp ha))).mpr
        ⟨s.map (cut w p), by simpa using hlen, by simp [hls], hg.cut_map hp⟩)⟩
  apply Nat.card_le_card_of_injective f
  intro l l' he
  apply Subtype.ext
  have hmap : l.val.map (cut w p) = l'.val.map (cut w p) := congrArg Subtype.val he
  have hgood := ((mem_completions (good_single hr ha)).mp (List.mem_toFinset.mp l.2)).choose_spec.2.2
  have hgood' := ((mem_completions (good_single hr ha)).mp (List.mem_toFinset.mp l'.2)).choose_spec.2.2
  have hlen := congrArg List.length hmap
  simp only [List.length_map] at hlen
  apply List.ext_getElem hlen
  intro i hi hi'
  apply cut_inj hp (hgood.2.1 _ (List.getElem_mem hi)) (hgood'.2.1 _ (List.getElem_mem hi'))
  have hvals := congrArg (fun l : List ℕ => l.getD i 0) hmap
  change (l.val.map (cut w p)).getD i 0 = (l'.val.map (cut w p)).getD i 0 at hvals
  rw [getD_map_cut w p _ hi, getD_map_cut w p _ hi', List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ hi'] at hvals
  exact hvals

private theorem completionCount_single_eq_zero {w k a : ℕ} {rs : List Rule}
    (hr : ∀ r ∈ rs, 0 < r.last) (ha : a < w) :
    completionCount w rs k [a] = completionCount w rs k [0] := by
  by_cases h : a = 0
  · simp [h]
  · have h₁ := count_single_le_of_cut (k := k) hr (Nat.le_of_lt ha) ha
    have h₂ := count_single_le_of_cut (k := k) hr (p := w - a) (Nat.sub_le _ _)
      (show 0 < w by omega)
    have he₁ : cut w a a = 0 := by simp [cut]
    have he₂ : cut w (w - a) 0 = a := by unfold cut; split <;> omega
    exact le_antisymm (he₁ ▸ h₁) (he₂ ▸ h₂)

private theorem count_eq_cyclic (m n : ℕ) (h : 0 < m*n) :
    count m n = (m*n) * completionCount (m*n) (rules m n) (m*n-1) [0] := by
  rw [count_eq]
  have hw : m*n = (m*n-1) + 1 := by omega
  conv_lhs => congr; rfl; rfl; rw [hw]
  rw [completionCount, first_choices]
  have hmap : ((List.range (m*n)).map fun a =>
      completionCount (m*n) (rules m n) (m*n-1) [a]) =
      (List.range (m*n)).map (fun _ => completionCount (m*n) (rules m n) (m*n-1) [0]) :=
    List.map_congr_left fun _ ha => completionCount_single_eq_zero
      (fun _ => rules_pos) (List.mem_range.mp ha)
  simp only [List.nil_append]
  rw [hmap]
  change ((List.range (m*n)).map (Function.const ℕ
    (completionCount (m*n) (rules m n) (m*n-1) [0]))).sum = _
  rw [List.map_const, List.length_range, List.sum_replicate_nat]

private def available (w : ℕ) (p : List ℕ) : List ℕ :=
  (List.range w).filter fun x => !p.contains x

private theorem available_append (w : ℕ) (p : List ℕ) (x : ℕ) :
    available w (p ++ [x]) = (available w p).erase x := by
  have hn : (available w p).Nodup := List.nodup_range.filter _
  rw [hn.erase_eq_filter]
  simp only [available, List.filter_filter]
  apply List.filter_congr
  intro y _
  simp only [List.contains_append, List.contains_cons, List.contains_nil, Bool.or_false,
    Bool.not_or, bne]
  exact Bool.and_comm _ _

def schedule (rs : List Rule) (i k : ℕ) : List (List Rule) :=
  (List.range' i k).map (testsAt rs)

/-- The implementation carries unused heights and the remaining rule lists. -/
def run : List (List Rule) → List ℕ → List ℕ → ℕ
  | [], _, _ => 1
  | tests :: rest, unused, p =>
    ((unused.filter fun x => tests.all fun r => r.ok (p ++ [x])).map
      fun x => run rest (unused.erase x) (p ++ [x])).sum

private theorem run_eq (w : ℕ) (rs : List Rule) (k : ℕ) (p : List ℕ) :
    run (schedule rs p.length k) (available w p) p = completionCount w rs k p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [schedule, List.range'_succ, List.map_cons, run, completionCount, choices]
    rw [show (List.filter (fun x => (testsAt rs p.length).all
        fun r => r.ok (p ++ [x])) (available w p)) = choices w rs p by
      simp only [available, choices, List.filter_filter, Bool.and_comm]]
    dsimp only [choices]
    congr 2
    funext x
    rw [← available_append]
    simpa only [schedule, List.length_append, List.length_singleton] using ih (p ++ [x])


/-- A cyclic order has exactly one cut with cell zero at level zero. -/
theorem count_normalized (m n : ℕ) (h : 0 < m*n) :
    count m n = (m*n) * run (schedule (rules m n) 1 (m*n-1))
      (List.range' 1 (m*n-1)) [0] := by
  rw [count_eq_cyclic m n h, ← run_eq]
  congr 1
  have hr : available (m*n) [0] = List.range' 1 (m*n-1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    rw [hk]
    simp [available, List.range_eq_range', List.range'_succ, List.filter_eq_self,
      List.mem_range']; omega
  simp only [hr, List.length_singleton]

/-- Expose one search layer with no completed rules. -/
theorem run_empty_step (tests : List (List Rule)) (unused p : List ℕ) :
    run ([] :: tests) unused p =
      (unused.map fun x => run tests (unused.erase x) (p ++ [x])).sum := by
  simp [run]

end LeapsInBounds.Proofs.MapFoldingEnumeration
