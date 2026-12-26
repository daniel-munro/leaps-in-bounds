module
public import LeapsInBounds.Proofs.BandTwoEndBounds

/-! Generic cyclic separation and linear convexity lemmas for overlapping
end-band images. No alterations to the trusted folding criterion. -/
@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Proofs.MapFoldingExtension (cross_cases)
set_option maxHeartbeats 3000000

theorem cut_change {w p q x : ℕ} (hp : p<w) (hq : q<w) (hx : x<w) :
    cut w (cut w p q) (cut w p x)=cut w q x := by
  unfold cut
  split <;> split <;> split <;> split <;> omega

theorem normalize_twice {m n : ℕ} (a b : Fin m × Fin n) (l : Fold m n) :
    normalize a (normalize b l).val=normalize a l := by
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply Fin.ext
  change cut (m*n) (cut (m*n) (l.val b).val (l.val a).val)
    (cut (m*n) (l.val b).val (l.val x).val)=cut (m*n) (l.val a).val (l.val x).val
  exact cut_change (l.val b).isLt (l.val a).isLt (l.val x).isLt

theorem normalize_rooted {m n : ℕ} {a : Fin m × Fin n} (l : Rooted a) :
    normalize a l.val=l := by
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply Fin.ext
  change cut (m*n) (l.val.val a).val (l.val.val x).val=(l.val.val x).val
  rw [l.property]; simp [cut]

theorem normalize_inj_root {m n : ℕ} (a b : Fin m × Fin n) :
    Function.Injective (fun l : Rooted a => normalize b l.val) := by
  intro x y h
  have hh := congrArg (fun r : Rooted b => normalize a r.val) h
  simpa only [normalize_twice,normalize_rooted] using hh

/-- Every pair of points of P is nonalternating with every pair
of points in its complement. This does not depend on a cyclic cut. -/
def Separated {α : Type*} {N : ℕ} (l : α → Fin N) (P : α → Prop) : Prop :=
  ∀ a b c d, P a → P b → ¬P c → ¬P d →
    ¬ Cross (l a).val (l b).val (l c).val (l d).val

/-- Convexity of a subset of linearly ranked points. -/
def RankConvex {α : Type*} {N : ℕ} (l : α → Fin N) (P : α → Prop) : Prop :=
  ∀ a b c, P a → P b → (l a).val < (l c).val →
    (l c).val < (l b).val → P c

theorem separated_cut {α : Type*} {N : ℕ} (l : α → Fin N)
    (P : α → Prop) (p : ℕ) (hp : p≤N) :
    Separated (fun x => cutting N p hp (l x)) P ↔ Separated l P := by
  constructor <;> intro h a b c d ha hb hc hd
  · have hh := h a b c d ha hb hc hd
    change ¬ Cross (cut N p (l a).val) (cut N p (l b).val)
      (cut N p (l c).val) (cut N p (l d).val) at hh
    rwa [cross_cut hp (l a).isLt (l b).isLt (l c).isLt (l d).isLt] at hh
  · change ¬ Cross (cut N p (l a).val) (cut N p (l b).val)
      (cut N p (l c).val) (cut N p (l d).val)
    rw [cross_cut hp (l a).isLt (l b).isLt (l c).isLt (l d).isLt]
    exact h a b c d ha hb hc hd

theorem separated_normalize {m n : ℕ} (a : Fin m × Fin n) (l : Fold m n)
    (P : Fin m × Fin n → Prop) :
    Separated (normalize a l).val.val P ↔ Separated l.val P :=
  separated_cut l.val P _ (Nat.le_of_lt (l.val a).isLt)

theorem convex_of_sep_inj {α : Type*} {N : ℕ} {l : α → Fin N} {P : α → Prop}
    (hi : Function.Injective l) (h : Separated l P)
    {z : α} (hz : ¬P z) (hzero : (l z).val=0) :
    RankConvex l P := by
  intro a b c ha hb hac hcb
  by_contra hc
  have hh := h a b z c ha hb hz hc
  rw [cross_cases] at hh
  have hza : (l z).val < (l a).val := by
    have hne : (l z).val≠(l a).val := fun h => hz ((hi (Fin.ext h)).symm ▸ ha)
    omega
  omega

theorem sep_of_convex {α : Type*} {N : ℕ} {l : α → Fin N}
    {P : α → Prop} (h : RankConvex l P) : Separated l P := by
  intro a b c d ha hb hc hd hh
  rw [cross_cases] at hh
  -- A crossing places one complement point between the P pair.
  rcases hh with hh|hh|hh|hh|hh|hh|hh|hh
  · exact hc (h a b c ha hb hh.1 hh.2.1)
  · exact hd (h a b d ha hb hh.1 hh.2.1)
  · exact hc (h b a c hb ha hh.1 hh.2.1)
  · exact hd (h b a d hb ha hh.1 hh.2.1)
  · exact hd (h a b d ha hb hh.2.1 hh.2.2)
  · exact hd (h b a d hb ha hh.2.1 hh.2.2)
  · exact hc (h a b c ha hb hh.2.1 hh.2.2)
  · exact hc (h b a c hb ha hh.2.1 hh.2.2)

theorem convex_union {α : Type*} {N : ℕ} {l : α → Fin N} {P Q : α → Prop}
    (hp : RankConvex l P) (hq : RankConvex l Q)
    (t : α) (htp : P t) (htq : Q t) (hi : Function.Injective l) :
    RankConvex l (fun x => P x ∨ Q x) := by
  intro a b c ha hb hac hcb
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact Or.inl (hp a b c ha hb hac hcb)
  · rcases lt_trichotomy (l c).val (l t).val with hlt|heq|hgt
    · exact Or.inl (hp a t c ha htp hac hlt)
    · have hct := hi (Fin.ext heq)
      exact Or.inl (hct.symm ▸ htp)
    · exact Or.inr (hq t b c htq hb hgt hcb)
  · rcases lt_trichotomy (l c).val (l t).val with hlt|heq|hgt
    · exact Or.inr (hq a t c ha htq hac hlt)
    · have hct := hi (Fin.ext heq)
      exact Or.inr (hct.symm ▸ htq)
    · exact Or.inl (hp t b c htp hb hgt hcb)
  · exact Or.inr (hq a b c ha hb hac hcb)

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds
