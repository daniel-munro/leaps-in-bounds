module
public import LeapsInBounds.Statements.Folding

/-! Cyclic normalization for actual trusted Folding subtype. -/
@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Folding

def cut (w p x : ℕ) : ℕ := if p ≤ x then x - p else x + w - p

theorem cut_lt {w p x : ℕ} (hp : p ≤ w) (hx : x < w) : cut w p x < w := by
  unfold cut; split <;> omega

theorem cut_inv {w p x : ℕ} (hp : p ≤ w) (hx : x < w) :
    cut w (w-p) (cut w p x) = x := by
  unfold cut; split <;> split <;> omega

theorem cut_same {w p : ℕ} : cut w p p = 0 := by simp [cut]

theorem cross_swap (a b c d : ℕ) : Cross a b c d ↔ Cross c d a b := by
  unfold Cross; exact or_comm

theorem cross_rev_l (a b c d : ℕ) : Cross a b c d ↔ Cross b a c d := by
  simp [Cross, Nat.min_comm a b, Nat.max_comm a b]

theorem cross_rev_r (a b c d : ℕ) : Cross a b c d ↔ Cross a b d c := by
  simp [Cross, Nat.min_comm c d, Nat.max_comm c d]

theorem pos_cross {w p a b c d : ℕ} (hp : p ≤ w) (hd : d < w)
    (hac : a < c) (hcb : c < b) (hbd : b < d) :
    Cross (cut w p a) (cut w p b) (cut w p c) (cut w p d) := by
  unfold cut Cross
  split <;> split <;> split <;> split <;> omega

theorem cross_cut_forward {w p a b c d : ℕ} (hp : p ≤ w) (ha : a < w) (hb : b < w)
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

theorem cross_cut {w p a b c d : ℕ} (hp : p ≤ w) (ha : a < w) (hb : b < w)
    (hc : c < w) (hd : d < w) :
    Cross (cut w p a) (cut w p b) (cut w p c) (cut w p d) ↔ Cross a b c d := by
  refine ⟨fun h => ?_, cross_cut_forward hp ha hb hc hd⟩
  have hh := cross_cut_forward (Nat.sub_le w p) (cut_lt hp ha)
    (cut_lt hp hb) (cut_lt hp hc) (cut_lt hp hd) h
  simpa only [cut_inv hp ha, cut_inv hp hb, cut_inv hp hc, cut_inv hp hd] using hh

def cutting (w p : ℕ) (hp : p ≤ w) : Fin w ≃ Fin w where
  toFun x := ⟨cut w p x.val, cut_lt hp x.isLt⟩
  invFun x := ⟨cut w (w-p) x.val, cut_lt (Nat.sub_le w p) x.isLt⟩
  left_inv x := Fin.ext (cut_inv hp x.isLt)
  right_inv x := by
    apply Fin.ext
    change cut w p (cut w (w-p) x.val) = x.val
    have h := cut_inv (Nat.sub_le w p) x.isLt
    rwa [show w-(w-p)=p by omega] at h

theorem rotate_folding {m n p : ℕ} (hp : p ≤ m*n)
    {l : Fin m × Fin n ≃ Fin (m*n)} (hl : IsFolding l) :
    IsFolding (l.trans (cutting (m*n) p hp)) := by
  constructor
  · intro a b c d hab hb hcd hd hpar
    change ¬Cross (cut _ _ (l a).val) (cut _ _ (l b).val)
      (cut _ _ (l c).val) (cut _ _ (l d).val)
    rw [cross_cut hp (l a).isLt (l b).isLt (l c).isLt (l d).isLt]
    exact hl.1 a b c d hab hb hcd hd hpar
  · intro a b c d hab hb hcd hd hpar
    change ¬Cross (cut _ _ (l a).val) (cut _ _ (l b).val)
      (cut _ _ (l c).val) (cut _ _ (l d).val)
    rw [cross_cut hp (l a).isLt (l b).isLt (l c).isLt (l d).isLt]
    exact hl.2 a b c d hab hb hcd hd hpar

def Fold (m n : ℕ) := {l : Fin m × Fin n ≃ Fin (m*n) // IsFolding l}
def Rooted {m n : ℕ} (a : Fin m × Fin n) :=
  {l : Fold m n // (l.val a).val = 0}

noncomputable def normalize {m n : ℕ} (a : Fin m × Fin n) (l : Fold m n) : Rooted a :=
  ⟨⟨l.val.trans (cutting (m*n) (l.val a).val (Nat.le_of_lt (l.val a).isLt)),
    rotate_folding _ l.property⟩, by change cut (m*n) (l.val a).val (l.val a).val = 0; simp [cut]⟩

noncomputable def denormalize {m n : ℕ} {a : Fin m × Fin n}
    (l : Rooted a) (p : Fin (m*n)) : Fold m n :=
  ⟨l.val.val.trans (cutting (m*n) (m*n-p.val) (Nat.sub_le _ _)),
    rotate_folding _ l.val.property⟩

theorem denormalize_anchor {m n : ℕ} {a : Fin m × Fin n}
    (l : Rooted a) (p : Fin (m*n)) :
    (denormalize l p).val a = p := by
  apply Fin.ext
  change cut (m*n) (m*n-p.val) (l.val.val a).val = p.val
  rw [l.property]
  unfold cut
  split <;> omega

theorem normalize_denormalize {m n : ℕ} {a : Fin m × Fin n}
    (l : Rooted a) (p : Fin (m*n)) : normalize a (denormalize l p) = l := by
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply Fin.ext
  change cut (m*n) ((denormalize l p).val a).val
    (cut (m*n) (m*n-p.val) (l.val.val x).val) = (l.val.val x).val
  rw [denormalize_anchor]
  have h := cut_inv (Nat.sub_le (m*n) p.val) (l.val.val x).isLt
  rwa [show m*n-(m*n-p.val)=p.val by have := p.isLt; omega] at h

theorem denormalize_normalize {m n : ℕ} (a : Fin m × Fin n) (l : Fold m n) :
    denormalize (normalize a l) (l.val a) = l := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply Fin.ext
  exact cut_inv (Nat.le_of_lt (l.val a).isLt) (l.val x).isLt

noncomputable def rootEquiv {m n : ℕ} (a : Fin m × Fin n) :
    Fold m n ≃ Rooted a × Fin (m*n) where
  toFun l := (normalize a l, l.val a)
  invFun q := denormalize q.1 q.2
  left_inv := denormalize_normalize a
  right_inv q := Prod.ext (normalize_denormalize q.1 q.2) (denormalize_anchor q.1 q.2)

theorem count_rooted {m n : ℕ} (a : Fin m × Fin n) :
    count m n = (m*n) * Nat.card (Rooted a) := by
  change Nat.card (Fold m n) = _
  rw [Nat.card_congr (rootEquiv a), Nat.card_prod, Nat.card_fin, Nat.mul_comm]

end LeapsInBounds.Proofs.BoundaryBand
