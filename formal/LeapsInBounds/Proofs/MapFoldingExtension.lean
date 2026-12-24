module

public import LeapsInBounds.Statements.Folding
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Preorder.Finite

/-!
# Boundary-strip doubling of planar map foldings

The new final column duplicates the old boundary-column cells in neighboring
integer slots, with alternating row reversal. Compression by relative rank
provides a fine stack equivalence. Both horizontal and vertical crease
noncrossing and recovery of the coarse stack and reversal parameter are
proved. This yields at least twice as many foldings in each extended map.

This file proves the generic extension and iteration theorems. Separate modules instantiate the exact known small base counts.

Tessera (AI-assisted ChatGPT research), 2026-12-24.
Cyclic normalization and the map-folding criterion are existing Lunnon
results; this file only formalizes the simpler unnormalized duplication.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingExtension

open LeapsInBounds.Folding
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

/-- Crossing depends only on relative order. -/
theorem cross_cases (a b c d : ℕ) :
    Cross a b c d ↔
      (a < c ∧ c < b ∧ b < d) ∨ (a < d ∧ d < b ∧ b < c) ∨
      (b < c ∧ c < a ∧ a < d) ∨ (b < d ∧ d < a ∧ a < c) ∨
      (c < a ∧ a < d ∧ d < b) ∨ (c < b ∧ b < d ∧ d < a) ∨
      (d < a ∧ a < c ∧ c < b) ∨ (d < b ∧ b < c ∧ c < a) := by
  unfold Cross
  by_cases h : a ≤ b <;> by_cases g : c ≤ d
  · rw [min_eq_left h, min_eq_left g, max_eq_right h, max_eq_right g]
    constructor
    · intro hh
      rcases hh with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
    · intro hh
      rcases hh with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
      all_goals first | exact Or.inl h1 | exact Or.inr h1 | omega
  · have g' : d ≤ c := by omega
    rw [min_eq_left h, min_eq_right g', max_eq_right h, max_eq_left g']
    constructor
    · intro hh
      rcases hh with h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))))
    · intro hh
      rcases hh with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
      all_goals first | exact Or.inl h1 | exact Or.inr h1 | omega
  · have h' : b ≤ a := by omega
    rw [min_eq_right h', min_eq_left g, max_eq_left h', max_eq_right g]
    constructor
    · intro hh
      rcases hh with h1 | h1
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
    · intro hh
      rcases hh with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
      all_goals first | exact Or.inl h1 | exact Or.inr h1 | omega
  · have h' : b ≤ a := by omega
    have g' : d ≤ c := by omega
    rw [min_eq_right h', min_eq_right g', max_eq_left h', max_eq_left g']
    constructor
    · intro hh
      rcases hh with h1 | h1
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))))
    · intro hh
      rcases hh with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
      all_goals first | exact Or.inl h1 | exact Or.inr h1 | omega

/-- If one pair is consecutive integer levels, it cannot cross any pair. -/
theorem cross_not_consecutive {a b c d : ℕ} (h : a + 1 = b ∨ b + 1 = a) :
    ¬ Cross a b c d := by
  rw [cross_cases]
  intro hh
  rcases hh with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega

theorem cross_symm (a b c d : ℕ) :
    Cross a b c d ↔ Cross c d a b := by
  unfold Cross
  exact or_comm

/-- Different parent intervals preserve strict order after assigning each one two slots. -/
theorem slot_lt_iff {a b x y : ℕ} (hx : x < 2) (hy : y < 2) (hne : a ≠ b) :
    2*a+x < 2*b+y ↔ a < b := by omega

/-- Four pairwise distinct parent levels cannot acquire a new crossing by splitting into two slots. -/
theorem cross_slots_iff {a b c d x y z w : ℕ}
    (hx : x < 2) (hy : y < 2) (hz : z < 2) (hw : w < 2)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Cross (2*a+x) (2*b+y) (2*c+z) (2*d+w) ↔ Cross a b c d := by
  rw [cross_cases, cross_cases]
  simp only [slot_lt_iff hx hy hab, slot_lt_iff hy hx (Ne.symm hab),
    slot_lt_iff hx hz hac, slot_lt_iff hz hx (Ne.symm hac),
    slot_lt_iff hx hw had, slot_lt_iff hw hx (Ne.symm had),
    slot_lt_iff hy hz hbc, slot_lt_iff hz hy (Ne.symm hbc),
    slot_lt_iff hy hw hbd, slot_lt_iff hw hy (Ne.symm hbd),
    slot_lt_iff hz hw hcd, slot_lt_iff hw hz (Ne.symm hcd)]

/-- Two bundles joining the same ordered parent intervals with opposite slot orders are nested. -/
theorem cross_not_reversed_slots {a b x y z w : ℕ}
    (hx : x < 2) (hy : y < 2) (hz : z < 2) (hw : w < 2)
    (hab : a ≠ b) (hxy : x + y = 1) (hzw : z + w = 1) :
    ¬ Cross (2*a+x) (2*b+y) (2*a+z) (2*b+w) := by
  rw [cross_cases]
  intro hh
  rcases hh with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega

noncomputable def levels {α : Type*} [Fintype α] (f : α → ℕ) : Finset ℕ :=
  Finset.univ.image f

theorem card_levels {α : Type*} [Fintype α] (f : α → ℕ) (hf : Function.Injective f) :
    (levels f).card = Fintype.card α := by
  unfold levels
  rw [Finset.card_image_of_injective _ hf]
  simp

/-- Rank compression of distinct, not necessarily contiguous, integer levels. -/
noncomputable def rankEquiv {α : Type*} [Fintype α] (f : α → ℕ) (hf : Function.Injective f) :
    α ≃ Fin (Fintype.card α) :=
  let e : α ≃ levels f :=
    Equiv.ofBijective
      (fun p => ⟨f p, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩)
      ⟨fun p q h => hf (congrArg Subtype.val h),
       fun ⟨y, hy⟩ => by
         rcases Finset.mem_image.mp hy with ⟨p, _, rfl⟩
         exact ⟨p, rfl⟩⟩
  e.trans ((levels f).orderIsoOfFin (card_levels f hf)).symm.toEquiv

theorem rankEquiv_value {α : Type*} [Fintype α] (f : α → ℕ) (hf : Function.Injective f) (x : α) :
    (((levels f).orderIsoOfFin (card_levels f hf)) (rankEquiv f hf x)).val = f x := by
  simp [rankEquiv]
  rfl

theorem rankEquiv_lt {α : Type*} [Fintype α] (f : α → ℕ) (hf : Function.Injective f) (x y : α) :
    (rankEquiv f hf x).val < (rankEquiv f hf y).val ↔ f x < f y := by
  let iso := ((levels f).orderIsoOfFin (card_levels f hf))
  have h : iso (rankEquiv f hf x) < iso (rankEquiv f hf y) ↔
      rankEquiv f hf x < rankEquiv f hf y := iso.strictMono.lt_iff_lt
  change (iso (rankEquiv f hf x)).val < (iso (rankEquiv f hf y)).val ↔
      (rankEquiv f hf x).val < (rankEquiv f hf y).val at h
  rw [rankEquiv_value f hf x, rankEquiv_value f hf y] at h
  exact h.symm

theorem rankEquiv_cross {α : Type*} [Fintype α] (f : α → ℕ) (hf : Function.Injective f) (a b c d : α) :
    Cross (rankEquiv f hf a).val (rankEquiv f hf b).val
      (rankEquiv f hf c).val (rankEquiv f hf d).val ↔ Cross (f a) (f b) (f c) (f d) := by
  rw [cross_cases, cross_cases]
  simp only [rankEquiv_lt]

/-- Parent projection for extending width n+1 by one column. -/
def parent {m n : ℕ} (x : Fin m × Fin (n+2)) : Fin m × Fin (n+1) :=
  (x.1, ⟨min x.2.val n, by have := x.2.isLt; omega⟩)

def slot {m n : ℕ} (e : Fin 2) (x : Fin m × Fin (n+2)) : ℕ :=
  if x.2.val < n then 0
  else if x.2.val = n then (x.1.val+e.val)%2 else 1-(x.1.val+e.val)%2

theorem slot_lt {m n : ℕ} (e : Fin 2) (x : Fin m × Fin (n+2)) :
    slot (n:=n) e x < 2 := by
  unfold slot
  split
  · omega
  · split <;> omega

def raw {m n : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (e : Fin 2)
    (x : Fin m × Fin (n+2)) : ℕ :=
  2*(l (parent x)).val + slot e x

theorem raw_injective {m n : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (e : Fin 2) :
    Function.Injective (raw l e) := by
  intro a b h
  unfold raw at h
  have ha := slot_lt e a
  have hb := slot_lt e b
  have heq : l (parent a) = l (parent b) := Fin.ext (by omega)
  have hp := l.injective heq
  have hrow : a.1 = b.1 := congrArg (fun x : Fin m × Fin (n+1) => x.1) hp
  have hcol : min a.2.val n = min b.2.val n := congrArg (fun x => x.2.val) hp
  have hs : slot e a = slot e b := by omega
  apply Prod.ext hrow
  apply Fin.ext
  have aa := a.2.isLt
  have bb := b.2.isLt
  have hr : a.1.val = b.1.val := congrArg Fin.val hrow
  by_cases hla : a.2.val < n
  · have h : min a.2.val n = a.2.val := min_eq_left (by omega)
    by_cases hlb : b.2.val < n
    · rw [h, min_eq_left (show b.2.val ≤ n by omega)] at hcol
      exact hcol
    · rw [h, min_eq_right (show n ≤ b.2.val by omega)] at hcol
      omega
  · by_cases hlb : b.2.val < n
    · rw [min_eq_right (show n ≤ a.2.val by omega), min_eq_left (show b.2.val ≤ n by omega)] at hcol
      omega
    · by_cases hea : a.2.val = n <;> by_cases heb : b.2.val = n
      · omega
      · simp [slot, hla, hea, hlb, heb] at hs
        rw [hr] at hs
        omega
      · simp [slot, hla, hea, hlb, heb] at hs
        rw [hr] at hs
        omega
      · omega


open LeapsInBounds.Folding
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
theorem level_ne {m n : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1)))
    {a b : Fin m × Fin (n+2)} (h : parent a ≠ parent b) :
    (l (parent a)).val ≠ (l (parent b)).val := by
  intro eq
  exact h (l.injective (Fin.ext eq))

theorem parent_row {m n : ℕ} (x : Fin m × Fin (n+2)) :
    (parent x).1.val = x.1.val := rfl
theorem parent_col {m n : ℕ} (x : Fin m × Fin (n+2)) :
    (parent x).2.val = min x.2.val n := rfl

theorem parent_col_of_le {m n : ℕ} (x : Fin m × Fin (n+2)) (h : x.2.val ≤ n) :
    (parent x).2.val = x.2.val := by rw [parent_col, min_eq_left h]

theorem slot_row_complement {m n : ℕ} (e : Fin 2) (a b : Fin m × Fin (n+2))
    (hr : b.1.val = a.1.val+1) (hc : b.2 = a.2) (hn : n ≤ a.2.val) :
    slot e a + slot e b = 1 := by
  have hc' := congrArg Fin.val hc
  have hn' : n ≤ b.2.val := by omega
  by_cases h : a.2.val = n
  · have h' : b.2.val = n := by omega
    simp [slot, h, h']
    omega
  · have h' : b.2.val ≠ n := by omega
    simp only [slot, h, h', not_lt_of_ge hn, ite_false, not_lt_of_ge hn']
    omega

theorem raw_vertical {m n : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (e : Fin 2)
    (hl : IsFolding l) (a b c d : Fin m × Fin (n+2))
    (hab : b.1.val = a.1.val+1) (habc : b.2 = a.2)
    (hcd : d.1.val = c.1.val+1) (hcdc : d.2 = c.2)
    (hpar : a.1.val % 2 = c.1.val % 2) :
    ¬ Cross (raw l e a) (raw l e b) (raw l e c) (raw l e d) := by
  have hpb : (parent b).2 = (parent a).2 := Fin.ext (by simp [parent_col, habc])
  have hpd : (parent d).2 = (parent c).2 := Fin.ext (by simp [parent_col, hcdc])
  have hab' : (parent b).1.val = (parent a).1.val+1 := hab
  have hcd' : (parent d).1.val = (parent c).1.val+1 := hcd
  have hnab : parent a ≠ parent b := by
    intro h
    have h' := congrArg (fun x : Fin m × Fin (n+1) => x.1.val) h
    omega
  have hncd : parent c ≠ parent d := by
    intro h
    have h' := congrArg (fun x : Fin m × Fin (n+1) => x.1.val) h
    omega
  by_cases heq : parent a = parent c
  · have hrac : a.1.val = c.1.val := congrArg (fun x : Fin m × Fin (n+1) => x.1.val) heq
    have hcac : min a.2.val n = min c.2.val n :=
      congrArg (fun x : Fin m × Fin (n+1) => x.2.val) heq
    have heq' : parent b = parent d := by
      apply Prod.ext
      · exact Fin.ext (by change b.1.val = d.1.val; omega)
      · exact hpb.trans (by rw [heq]; exact hpd.symm)
    by_cases hbnd : n ≤ a.2.val
    · have hbnd' : n ≤ c.2.val := by
        rw [min_eq_right hbnd] at hcac
        by_contra h
        have h' : c.2.val < n := by omega
        rw [min_eq_left (by omega)] at hcac
        omega
      have hs1 := slot_row_complement e a b hab habc hbnd
      have hs2 := slot_row_complement e c d hcd hcdc hbnd'
      unfold raw
      rw [← heq, ← heq']
      exact cross_not_reversed_slots (slot_lt e a) (slot_lt e b) (slot_lt e c) (slot_lt e d)
        (level_ne l hnab) hs1 hs2
    · have hla : a.2.val < n := by omega
      have hlc : c.2.val < n := by
        rw [min_eq_left (show a.2.val ≤ n by omega)] at hcac
        by_contra h
        have h' : n ≤ c.2.val := by omega
        rw [min_eq_right h'] at hcac
        omega
      have hcolac : a.2 = c.2 := Fin.ext (by
        rw [min_eq_left (show a.2.val ≤ n by omega), min_eq_left (show c.2.val ≤ n by omega)] at hcac
        exact hcac)
      have hac : a = c := Prod.ext (Fin.ext hrac) hcolac
      have hbd : b = d := Prod.ext (Fin.ext (by omega)) (habc.trans (hcolac.trans hcdc.symm))
      rw [hac,hbd,cross_cases]
      omega
  · have hnad : parent a ≠ parent d := by
      intro h
      have h' := congrArg (fun x : Fin m × Fin (n+1) => x.1.val) h
      change a.1.val = d.1.val at h'
      omega
    have hnbc : parent b ≠ parent c := by
      intro h
      have h' := congrArg (fun x : Fin m × Fin (n+1) => x.1.val) h
      change b.1.val = c.1.val at h'
      omega
    have hnbd : parent b ≠ parent d := by
      intro h
      apply heq
      apply Prod.ext
      · apply Fin.ext
        have h' := congrArg (fun x : Fin m × Fin (n+1) => x.1.val) h
        omega
      · exact hpb.symm.trans ((congrArg Prod.snd h).trans hpd)
    unfold raw
    rw [cross_slots_iff (slot_lt e a) (slot_lt e b) (slot_lt e c) (slot_lt e d)
      (level_ne l hnab) (level_ne l heq) (level_ne l hnad)
      (level_ne l hnbc) (level_ne l hnbd) (level_ne l hncd)]
    exact hl.1 (parent a) (parent b) (parent c) (parent d) hab' hpb hcd' hpd hpar

theorem raw_horizontal_new {m n : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (e : Fin 2)
    (a b : Fin m × Fin (n+2)) (hab : b.2.val = a.2.val+1) (hr : b.1 = a.1)
    (hn : a.2.val = n) :
    raw l e a + 1 = raw l e b ∨ raw l e b + 1 = raw l e a := by
  have hnb : b.2.val = n+1 := by omega
  have hp : parent a = parent b := by
    apply Prod.ext
    · exact hr.symm
    · apply Fin.ext
      rw [parent_col, parent_col, hn, hnb]
      omega
  have hr' := congrArg Fin.val hr
  unfold raw
  rw [← hp]
  simp only [slot, hn, lt_self_iff_false, ite_false, ite_true, hnb]
  have h1 : ¬n+1 < n := by omega
  have h2 : ¬n+1 = n := by omega
  simp only [h1,h2,ite_false]
  omega

theorem raw_horizontal {m n : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (e : Fin 2)
    (hl : IsFolding l) (a b c d : Fin m × Fin (n+2))
    (hab : b.2.val = a.2.val+1) (habr : b.1 = a.1)
    (hcd : d.2.val = c.2.val+1) (hcdr : d.1 = c.1)
    (hpar : a.2.val % 2 = c.2.val % 2) :
    ¬ Cross (raw l e a) (raw l e b) (raw l e c) (raw l e d) := by
  by_cases ha : a.2.val = n
  · exact cross_not_consecutive (raw_horizontal_new l e a b hab habr ha)
  by_cases hc : c.2.val = n
  · rw [cross_symm]
    exact cross_not_consecutive (raw_horizontal_new l e c d hcd hcdr hc)
  have hb0 := b.2.isLt
  have hd0 := d.2.isLt
  have ha' : a.2.val ≤ n := by omega
  have hb' : b.2.val ≤ n := by omega
  have hc' : c.2.val ≤ n := by omega
  have hd' : d.2.val ≤ n := by omega
  have hpa := parent_col_of_le a ha'
  have hpb := parent_col_of_le b hb'
  have hpc := parent_col_of_le c hc'
  have hpd := parent_col_of_le d hd'
  have hab' : (parent b).2.val = (parent a).2.val+1 := by omega
  have hcd' : (parent d).2.val = (parent c).2.val+1 := by omega
  have hpar' : (parent a).2.val % 2 = (parent c).2.val % 2 := by omega
  have hprb : (parent b).1 = (parent a).1 := habr
  have hprd : (parent d).1 = (parent c).1 := hcdr
  have hnab : parent a ≠ parent b := by
    intro h
    have h' := congrArg (fun x : Fin m × Fin (n+1) => x.2.val) h
    omega
  have hncd : parent c ≠ parent d := by
    intro h
    have h' := congrArg (fun x : Fin m × Fin (n+1) => x.2.val) h
    omega
  by_cases heq : parent a = parent c
  · have hrow : a.1 = c.1 := congrArg (fun x : Fin m × Fin (n+1) => x.1) heq
    have hc0 := congrArg (fun x : Fin m × Fin (n+1) => x.2.val) heq
    have hcol : a.2 = c.2 := Fin.ext (by omega)
    have hac : a = c := Prod.ext hrow hcol
    have hbd : b = d := Prod.ext (habr.trans (hrow.trans hcdr.symm)) (Fin.ext (by omega))
    rw [hac,hbd,cross_cases]
    omega
  · have hnad : parent a ≠ parent d := by
      intro h
      have h' := congrArg (fun x : Fin m × Fin (n+1) => x.2.val) h
      omega
    have hnbc : parent b ≠ parent c := by
      intro h
      have h' := congrArg (fun x : Fin m × Fin (n+1) => x.2.val) h
      omega
    have hnbd : parent b ≠ parent d := by
      intro h
      apply heq
      apply Prod.ext
      · exact hprb.symm.trans ((congrArg Prod.fst h).trans hprd)
      · have h' := congrArg (fun x : Fin m × Fin (n+1) => x.2.val) h
        exact Fin.ext (by omega)
    unfold raw
    rw [cross_slots_iff (slot_lt e a) (slot_lt e b) (slot_lt e c) (slot_lt e d)
      (level_ne l hnab) (level_ne l heq) (level_ne l hnad)
      (level_ne l hnbc) (level_ne l hnbd) (level_ne l hncd)]
    exact hl.2 (parent a) (parent b) (parent c) (parent d) hab' hprb hcd' hprd hpar'


open LeapsInBounds.Folding
set_option maxHeartbeats 1000000
noncomputable def extended {m n : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (e : Fin 2) :
    Fin m × Fin (n+2) ≃ Fin (m*(n+2)) :=
  (rankEquiv (raw l e) (raw_injective l e)).trans (finCongr (by simp))

theorem extended_lt {m n : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (e : Fin 2)
    (a b : Fin m × Fin (n+2)) :
    (extended l e a).val < (extended l e b).val ↔ raw l e a < raw l e b := by
  change (rankEquiv (raw l e) (raw_injective l e) a).val <
    (rankEquiv (raw l e) (raw_injective l e) b).val ↔ _
  exact rankEquiv_lt _ _ _ _

theorem extended_folding {m n : ℕ} {l : Fin m × Fin (n+1) ≃ Fin (m*(n+1))} (hl : IsFolding l) (e : Fin 2) :
    IsFolding (extended l e) := by
  constructor
  · intro a b c d hab hc hcd hcc hp
    change ¬ Cross (rankEquiv (raw l e) (raw_injective l e) a).val
      (rankEquiv (raw l e) (raw_injective l e) b).val
      (rankEquiv (raw l e) (raw_injective l e) c).val
      (rankEquiv (raw l e) (raw_injective l e) d).val
    rw [rankEquiv_cross]
    exact raw_vertical l e hl a b c d hab hc hcd hcc hp
  · intro a b c d hab hr hcd hrr hp
    change ¬ Cross (rankEquiv (raw l e) (raw_injective l e) a).val
      (rankEquiv (raw l e) (raw_injective l e) b).val
      (rankEquiv (raw l e) (raw_injective l e) c).val
      (rankEquiv (raw l e) (raw_injective l e) d).val
    rw [rankEquiv_cross]
    exact raw_horizontal l e hl a b c d hab hr hcd hrr hp

def oldCell {m n : ℕ} (a : Fin m × Fin (n+1)) : Fin m × Fin (n+2) :=
  (a.1, ⟨a.2.val, by have := a.2.isLt; omega⟩)

theorem parent_old {m n : ℕ} (a : Fin m × Fin (n+1)) : parent (oldCell a) = a := by
  apply Prod.ext
  · rfl
  · apply Fin.ext
    rw [parent_col]
    change min a.2.val n = a.2.val
    exact min_eq_left (by have := a.2.isLt; omega)

theorem extended_old_lt {m n : ℕ} (l : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (e : Fin 2)
    (a b : Fin m × Fin (n+1)) :
    (extended l e (oldCell a)).val < (extended l e (oldCell b)).val ↔ (l a).val < (l b).val := by
  rw [extended_lt]
  by_cases h : a=b
  · subst b
    simp
  · unfold raw
    rw [parent_old, parent_old]
    exact slot_lt_iff (slot_lt e (oldCell a)) (slot_lt e (oldCell b))
      (fun eq => h (l.injective (Fin.ext eq)))

theorem base_recover {m n : ℕ} {l k : Fin m × Fin (n+1) ≃ Fin (m*(n+1))} {e f : Fin 2}
    (h : extended l e = extended k f) : l = k := by
  have hlt : ∀ a b, (l a).val < (l b).val ↔ (k a).val < (k b).val := by
    intro a b
    rw [← extended_old_lt l e a b, ← extended_old_lt k f a b, h]
  let g : Fin (m*(n+1)) → Fin (m*(n+1)) := fun i => k (l.symm i)
  have hmono : StrictMono g := by
    intro i j hij
    change k (l.symm i) < k (l.symm j)
    exact (hlt (l.symm i) (l.symm j)).mp (by simpa)
  have gid := hmono.eq_id
  apply Equiv.ext
  intro a
  have hv := congrFun gid (l a)
  simpa [g] using hv.symm

theorem slot_recover {m n : ℕ} (hm : 0<m) {l k : Fin m × Fin (n+1) ≃ Fin (m*(n+1))}
    {e f : Fin 2} (h : extended l e = extended k f) : e = f := by
  let a : Fin m × Fin (n+2) := (⟨0,hm⟩, ⟨n,by omega⟩)
  let b : Fin m × Fin (n+2) := (⟨0,hm⟩, ⟨n+1,by omega⟩)
  have hp : parent a = parent b := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      simp [parent_col,a,b]
  have hl (u : Fin m × Fin (n+1) ≃ Fin (m*(n+1))) (v : Fin 2) :
      (extended u v a).val < (extended u v b).val ↔ v.val=0 := by
    rw [extended_lt]
    unfold raw
    rw [← hp]
    have hv := v.isLt
    simp [slot,a,b]
    omega
  have heq : e.val=0 ↔ f.val=0 := by rw [← hl l e, ← hl k f, h]
  have he := e.isLt
  have hf := f.isLt
  exact Fin.ext (by omega)

noncomputable def doubleMap {m n : ℕ} (x : {l : Fin m × Fin (n+1) ≃ Fin (m*(n+1)) // IsFolding l} × Fin 2) :
    {l : Fin m × Fin (n+2) ≃ Fin (m*(n+2)) // IsFolding l} :=
  ⟨extended x.1.val x.2, extended_folding x.1.property x.2⟩

theorem doubleMap_injective {m n : ℕ} (hm : 0<m) : Function.Injective (doubleMap (m:=m) (n:=n)) := by
  intro x y h
  have he : extended x.1.val x.2 = extended y.1.val y.2 :=
    congrArg Subtype.val h
  exact Prod.ext (Subtype.ext (base_recover he)) (slot_recover hm he)

/-- Formal one-column lower-bound extension: at least two distinct fine foldings per coarse folding. -/
theorem count_double (m n : ℕ) (hm : 0 < m) :
    2 * count m (n+1) ≤ count m (n+2) := by
  have h := Nat.card_le_card_of_injective (doubleMap (m:=m) (n:=n)) (doubleMap_injective hm)
  rw [Nat.card_prod, Nat.card_fin] at h
  simpa [count, Nat.mul_comm] using h



open LeapsInBounds.Folding
open LeapsInBounds.Proofs

theorem count_pow (m n d : ℕ) (hm : 0<m) :
    2^d * count m (n+1) ≤ count m (n+1+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : 2 * count m (n+1+d) ≤ count m (n+1+(d+1)) := by
      rw [show n+1+d = n+d+1 by omega, show n+1+(d+1) = n+d+2 by omega]
      exact count_double m (n+d) hm
    rw [pow_succ', Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 ih).trans h

end LeapsInBounds.Proofs.MapFoldingExtension
