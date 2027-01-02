module
public import LeapsInBounds.Proofs.BandTwoEndBounds
/-!
Two strips of different widths.

Based on the disjoint-strip proof in LeapsInBounds.Proofs.BandDisjoint
(MIT). The extra transport below allows the two source widths to differ.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds.Mixed
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Proofs.MapFoldingBlocks
set_option maxHeartbeats 1200000

def clip {m N : ℕ} (q : ℕ) (h : q ≤ N) (a : Fin m × Fin (N+1)) :
    Fin m × Fin (N+1) := (a.1,⟨max a.2.val q,by omega⟩)

private theorem clip_rep {m l q : ℕ} (h : q ≤ l+q) (a : Fin m × Fin (l+q+1)) :
    clip q h a = leftRep (n:=l) a := by
  apply Prod.ext
  · rfl
  · apply Fin.ext
    rw [leftRep_col]
    rfl

def leftRoot (m l : ℕ) (hl : 1≤l) : Fin (m+1) × Fin (l+1) := (0,⟨1,by omega⟩)

private theorem left_access {m N l q : ℕ} (e : N=l+q) (hl : 1≤l) (h : q ≤ N)
    (A : Fin (m+1) × Fin (N+1)) (ha : A.1=0) (hb : A.2.val=q+1) :
    ∃ g : Rooted (leftRoot m l hl) × Pattern q → Rooted A,
      Function.Injective g ∧
      (∀ x y, x.2=y.2 → ∀ a b, clip q h a=clip q h b →
        (((g x).val.val a).val < ((g x).val.val b).val ↔
        ((g y).val.val a).val < ((g y).val.val b).val)) ∧
      (∀ x a b, clip q h a≠clip q h b →
        (((g x).val.val a).val < ((g x).val.val b).val ↔
        ((g x).val.val (clip q h a)).val < ((g x).val.val (clip q h b)).val)) := by
  subst N
  have aa : A = flipCell (m+1) (l+q+1) (keep (flipCell (m+1) (l+1) (leftRoot m l hl))) := by
    apply Prod.ext
    · exact ha
    · apply Fin.ext
      rw [hb,flip_col]
      change q+1=l+q+1-((flipCell (m+1) (l+1) (leftRoot m l hl)).2.val+1)
      rw [flip_col]
      change q+1=l+q+1-(l+1-(1+1)+1)
      omega
  subst A
  have h0 : 0<(leftRoot m l hl).2.val := by change 0<1; decide
  refine ⟨leftAt h0,leftAt_injective h0,?_,?_⟩
  · intro x y he a b hp
    rw [clip_rep,clip_rep] at hp
    change (leftBand x.1.val.val x.2 a).val < (leftBand x.1.val.val x.2 b).val ↔
      (leftBand y.1.val.val y.2 a).val < (leftBand y.1.val.val y.2 b).val
    rw [he]
    exact left_order_same _ _ _ hp
  · intro x a b hp
    rw [clip_rep,clip_rep] at hp ⊢
    exact left_order_replace _ _ hp

def full (m n p q : ℕ) (h : q+2≤n) : Fin (m+1) × Fin (n+p+1) :=
  keep (ar m n q h)

def inside {m n q : ℕ} (p : ℕ) (h : q+2≤n) :
    Fin (m+1) × Fin (n-q+1) ↪ Fin (m+1) × Fin (n+p+1) :=
  embedCell 0 q (by omega) (by omega)

theorem inside_anchor {m n q : ℕ} (p : ℕ) (h : q+2≤n) :
    inside p h (ai m n q h)=full m n p q h := by
  apply Prod.ext
  · rfl
  · apply Fin.ext
    change q+1=q+1
    rfl

noncomputable def trimEquiv {m n q : ℕ} (p : ℕ) (h : q+2≤n)
    (l : Fin (m+1) × Fin (n+p+1) ≃ Fin ((m+1)*(n+p+1))) :
    Fin (m+1) × Fin (n-q+1) ≃ Fin ((m+1)*(n-q+1)) :=
  restrictEquiv 0 q (by omega) (by omega) l

theorem trim_valid {m n q : ℕ} (p : ℕ) (h : q+2≤n)
    (l : Fin (m+1) × Fin (n+p+1) ≃ Fin ((m+1)*(n+p+1))) (hl : IsFolding l) :
    IsFolding (trimEquiv p h l) :=
  isFolding_restrict (r:=m+1) (s:=n-q+1) 0 q (by omega) (by omega) hl

theorem trim_lt {m n q : ℕ} (p : ℕ) (h : q+2≤n)
    (l : Fin (m+1) × Fin (n+p+1) ≃ Fin ((m+1)*(n+p+1)))
    (a b : Fin (m+1) × Fin (n-q+1)) :
    (trimEquiv p h l a).val < (trimEquiv p h l b).val ↔
      (l (inside p h a)).val < (l (inside p h b)).val := by
  let iso := levelOrderIso 0 q (by omega : 0+(m+1)≤m+1) (by omega : q+(n-q+1)≤n+p+1) l
  have ha : ((iso (trimEquiv p h l a)).val).val=(l (inside p h a)).val :=
    congrArg Fin.val (levelOrderIso_restrictEquiv 0 q _ _ l a)
  have hb : ((iso (trimEquiv p h l b)).val).val=(l (inside p h b)).val :=
    congrArg Fin.val (levelOrderIso_restrictEquiv 0 q _ _ l b)
  rw [←ha,←hb]
  change trimEquiv p h l a < trimEquiv p h l b ↔ iso (trimEquiv p h l a) < iso (trimEquiv p h l b)
  exact iso.strictMono.lt_iff_lt.symm

theorem trim_rooted {m n q : ℕ} (p : ℕ) (h : q+2≤n) (l : Rooted (full m n p q h)) :
    (trimEquiv p h l.val.val (ai m n q h)).val=0 := by
  by_contra hn
  let e := trimEquiv p h l.val.val
  let b := e.symm ⟨0,Nat.zero_lt_of_lt (e (ai m n q h)).isLt⟩
  have hb : (e b).val < (e (ai m n q h)).val := by
    simp only [b, Equiv.apply_symm_apply]
    exact Nat.pos_of_ne_zero hn
  have hc := (trim_lt p h l.val.val b (ai m n q h)).mp hb
  rw [inside_anchor p h,l.property] at hc
  omega

noncomputable def trim {m n q : ℕ} (p : ℕ) (h : q+2≤n) (l : Rooted (full m n p q h)) :
    Rooted (ai m n q h) :=
  ⟨⟨trimEquiv p h l.val.val,trim_valid p h l.val.val l.val.property⟩,trim_rooted p h l⟩

def middle {m n q : ℕ} (p : ℕ) (h : q+2≤n) (a : Fin (m+1) × Fin (n+p+1)) :
    Fin (m+1) × Fin (n-q+1) :=
  (a.1,⟨max (min a.2.val n) q-q,by omega⟩)

theorem middle_inside {m n q : ℕ} (p : ℕ) (h : q+2≤n) (a : Fin (m+1) × Fin (n+p+1)) :
    inside p h (middle p h a)=clip q (by omega) (rightRep (n:=n) a) := by
  apply Prod.ext
  · change (inside p h (middle p h a)).1 = (rightRep (n:=n) a).1
    rw [rightRep_row]
    apply Fin.ext
    change 0+a.1.val=a.1.val
    omega
  · apply Fin.ext
    change _ = max (rightRep (n:=n) a).2.val q
    rw [rightRep_col]
    change q+(max (min a.2.val n) q-q)=max (min a.2.val n) q
    omega

/-- The total distinguished by either expansion is at most the count of
the target plus the count of a middle map and two independent strips. -/
theorem H_mixed (m n p q : ℕ) (h : q+2 ≤ n) :
    H m n * H 0 (p+1) + H m (n-q+p) * H 0 (q+1) ≤
      H m (n+p) + H m (n-q) * (H 0 (p+1) * H 0 (q+1)) := by
  have hq : q ≤ n+p := by omega
  have hl : 1 ≤ n-q+p := by omega
  obtain ⟨g, hg, gs, gr⟩ := left_access (l:=n-q+p) (by omega) hl hq (full m n p q h) rfl rfl
  have ha : (ar m n q h).2.val<n := by change q+1<n; omega
  let f : Rooted (ar m n q h) × Pattern p → Rooted (full m n p q h) := rightAt ha
  let B := {l : Rooted (full m n p q h) // (∃ a, f a=l) ∧ (∃ b, g b=l)}
  let code : B → Rooted (ai m n q h) × Pattern p × Pattern q :=
    fun x => (trim p h x.val, (Classical.choose x.property.1).2, (Classical.choose x.property.2).2)
  have inj : Function.Injective code := by
    intro x y he
    let rx := Classical.choose x.property.1
    let ry := Classical.choose y.property.1
    let lx := Classical.choose x.property.2
    let ly := Classical.choose y.property.2
    have hxR : f rx=x.val := Classical.choose_spec x.property.1
    have hyR : f ry=y.val := Classical.choose_spec y.property.1
    have hxL : g lx=x.val := Classical.choose_spec x.property.2
    have hyL : g ly=y.val := Classical.choose_spec y.property.2
    have hR : rx.2=ry.2 := congrArg (fun z : Rooted (ai m n q h) × Pattern p × Pattern q => z.2.1) he
    have hL : lx.2=ly.2 := congrArg (fun z : Rooted (ai m n q h) × Pattern p × Pattern q => z.2.2) he
    have hC : trim p h x.val=trim p h y.val := congrArg (fun z : Rooted (ai m n q h) × Pattern p × Pattern q => z.1) he
    let X := x.val.val.val
    let Y := y.val.val.val
    have exR : X=fineBand rx.1.val.val rx.2 := congrArg (fun t => t.val.val) hxR.symm
    have eyR : Y=fineBand ry.1.val.val rx.2 := by
      rw [hR]
      exact congrArg (fun t => t.val.val) hyR.symm
    have exL : X=(g lx).val.val := congrArg (fun t => t.val.val) hxL.symm
    have eyL : Y=(g ly).val.val := congrArg (fun t => t.val.val) hyL.symm
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change X=Y
    apply orders_reconstruct X Y (rightRep (m:=m+1) (n:=n) (p:=p)) (clip q hq)
    · intro a b hp
      rw [exR,eyR]
      exact right_order_same _ _ _ hp
    · intro a b hp
      rw [exR]
      exact right_order_replace _ _ hp
    · intro a b hp
      rw [eyR]
      exact right_order_replace _ _ hp
    · intro a b hp
      rw [exL,eyL]
      exact gs lx ly hL a b hp
    · intro a b hp
      rw [exL]
      exact gr lx a b hp
    · intro a b hp
      rw [eyL]
      exact gr ly a b hp
    · intro a b
      have hh := congrArg (fun z : Rooted (ai m n q h) => z.val.val) hC
      change trimEquiv p h X=trimEquiv p h Y at hh
      rw [←middle_inside p h a,←middle_inside p h b,←trim_lt p h X,←trim_lt p h Y, hh]

  have hu := lower_union f g (rightAt_injective ha) hg code inj
  simp only [Nat.card_prod] at hu
  rw [rooted_card_eq (ar m n q h) (origin m n),
    rooted_card_eq (leftRoot m (n-q+p) hl) (origin m (n-q+p)),
    rooted_card_eq (full m n p q h) (origin m (n+p)),
    rooted_card_eq (ai m n q h) (origin m (n-q))] at hu
  exact hu

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds.Mixed
