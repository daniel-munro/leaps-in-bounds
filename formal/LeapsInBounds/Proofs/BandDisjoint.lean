module
public import LeapsInBounds.Proofs.BandTwoEndOrder
public import LeapsInBounds.Proofs.MapFoldingBlocks

/-! For two disjoint end bands with an unexpanded anchor between them, the
overlap of two rooted images injects into a rooted middle folding and its
two strip patterns. This formalizes the upper bound on the intersection
sufficient for inclusion-exclusion (an exact-intersection lower bound is
not required here). -/
@[expose] public section

namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Proofs.MapFoldingBlocks
set_option maxHeartbeats 3000000

def ar (m n p : ℕ) (h : p+2≤n) : Fin (m+1) × Fin (n+1) :=
  (0,⟨p+1,by omega⟩)

def al (m n p : ℕ) (h : p+2≤n) : Fin (m+1) × Fin (n+1) :=
  (0,⟨1,by omega⟩)

def af (m n p : ℕ) (h : p+2≤n) : Fin (m+1) × Fin (n+p+1) :=
  keep (ar m n p h)

def ai (m n p : ℕ) (h : p+2≤n) : Fin (m+1) × Fin (n-p+1) :=
  (0,⟨1,by omega⟩)

def inside {m n p : ℕ} (h : p+2≤n) :
    Fin (m+1) × Fin (n-p+1) ↪ Fin (m+1) × Fin (n+p+1) :=
  embedCell 0 p (by omega) (by omega)

theorem inside_anchor {m n p : ℕ} (h : p+2≤n) :
    inside h (ai m n p h)=af m n p h := by
  apply Prod.ext
  · rfl
  · apply Fin.ext
    change p+1=p+1
    rfl

theorem left_anchor {m n p : ℕ} (h : p+2≤n) :
    flipCell (m+1) (n+p+1) (keep (flipCell (m+1) (n+1) (al m n p h))) =
      af m n p h := by
  apply Prod.ext
  · rfl
  · apply Fin.ext
    rw [flip_col]
    change n+p+1-((flipCell (m+1) (n+1) (al m n p h)).2.val+1)=p+1
    rw [flip_col]
    change n+p+1-(n+1-(1+1)+1)=p+1
    omega

noncomputable def rightImage {m n p : ℕ} (h : p+2≤n)
    (x : Rooted (ar m n p h) × Pattern p) : Rooted (af m n p h) :=
  rightAt (show (ar m n p h).2.val<n by change p+1<n; omega) x

noncomputable def leftImage {m n p : ℕ} (h : p+2≤n)
    (x : Rooted (al m n p h) × Pattern p) : Rooted (af m n p h) := by
  let y := leftAt (show 0<(al m n p h).2.val by change 0<1; decide) x
  refine ⟨y.val, ?_⟩
  change (y.val.val (af m n p h)).val=0
  calc
    _ = (y.val.val (flipCell (m+1) (n+p+1) (keep (flipCell (m+1) (n+1) (al m n p h))))).val :=
      congrArg (fun a => (y.val.val a).val) (left_anchor h).symm
    _ = 0 := y.property

theorem rightImage_inj {m n p : ℕ} (h : p+2≤n) :
    Function.Injective (rightImage (m:=m) (n:=n) (p:=p) h) :=
  rightAt_injective (show (ar m n p h).2.val<n by change p+1<n; omega)

theorem leftImage_inj {m n p : ℕ} (h : p+2≤n) :
    Function.Injective (leftImage (m:=m) (n:=n) (p:=p) h) := by
  intro x y he
  apply leftAt_injective (a:=al m n p h) (p:=p) (show 0<(al m n p h).2.val by change 0<1; decide)
  apply Subtype.ext
  exact congrArg (fun f : Rooted (af m n p h) => f.val) he

theorem rightImage_val {m n p : ℕ} (h : p+2≤n) (x : Rooted (ar m n p h) × Pattern p) :
    (rightImage h x).val.val=fineBand x.1.val.val x.2 := rfl

theorem leftImage_val {m n p : ℕ} (h : p+2≤n) (x : Rooted (al m n p h) × Pattern p) :
    (leftImage h x).val.val=leftBand x.1.val.val x.2 := rfl

noncomputable def trimEquiv {m n p : ℕ} (h : p+2≤n)
    (l : Fin (m+1) × Fin (n+p+1) ≃ Fin ((m+1)*(n+p+1))) :
    Fin (m+1) × Fin (n-p+1) ≃ Fin ((m+1)*(n-p+1)) :=
  restrictEquiv 0 p (by omega) (by omega) l

theorem trim_valid {m n p : ℕ} (h : p+2≤n)
    (l : Fin (m+1) × Fin (n+p+1) ≃ Fin ((m+1)*(n+p+1))) (hl : IsFolding l) :
    IsFolding (trimEquiv h l) :=
  isFolding_restrict (r:=m+1) (s:=n-p+1) 0 p (by omega) (by omega) hl

theorem trim_lt {m n p : ℕ} (h : p+2≤n)
    (l : Fin (m+1) × Fin (n+p+1) ≃ Fin ((m+1)*(n+p+1)))
    (a b : Fin (m+1) × Fin (n-p+1)) :
    (trimEquiv h l a).val < (trimEquiv h l b).val ↔
      (l (inside h a)).val < (l (inside h b)).val := by
  let iso := levelOrderIso 0 p (by omega : 0+(m+1)≤m+1) (by omega : p+(n-p+1)≤n+p+1) l
  have ha : ((iso (trimEquiv h l a)).val).val=(l (inside h a)).val :=
    congrArg Fin.val (levelOrderIso_restrictEquiv 0 p _ _ l a)
  have hb : ((iso (trimEquiv h l b)).val).val=(l (inside h b)).val :=
    congrArg Fin.val (levelOrderIso_restrictEquiv 0 p _ _ l b)
  rw [←ha,←hb]
  change trimEquiv h l a < trimEquiv h l b ↔ iso (trimEquiv h l a) < iso (trimEquiv h l b)
  exact iso.strictMono.lt_iff_lt.symm

theorem trim_rooted {m n p : ℕ} (h : p+2≤n) (l : Rooted (af m n p h)) :
    (trimEquiv h l.val.val (ai m n p h)).val=0 := by
  by_contra hn
  let e := trimEquiv h l.val.val
  let b := e.symm ⟨0,Nat.zero_lt_of_lt (e (ai m n p h)).isLt⟩
  have hb : (e b).val < (e (ai m n p h)).val := by
    simp only [b, Equiv.apply_symm_apply]
    exact Nat.pos_of_ne_zero hn
  have hc := (trim_lt h l.val.val b (ai m n p h)).mp hb
  rw [inside_anchor h,l.property] at hc
  omega

noncomputable def trim {m n p : ℕ} (h : p+2≤n) (l : Rooted (af m n p h)) :
    Rooted (ai m n p h) :=
  ⟨⟨trimEquiv h l.val.val,trim_valid h l.val.val l.val.property⟩,trim_rooted h l⟩

def middle {m n p : ℕ} (h : p+2≤n) (a : Fin (m+1) × Fin (n+p+1)) :
    Fin (m+1) × Fin (n-p+1) :=
  (a.1,⟨max (min a.2.val n) p-p,by omega⟩)

theorem middle_inside {m n p : ℕ} (h : p+2≤n) (a : Fin (m+1) × Fin (n+p+1)) :
    inside h (middle h a)=leftRep (n:=n) (rightRep (n:=n) a) := by
  apply Prod.ext
  · rw [leftRep_row,rightRep_row]
    apply Fin.ext
    change 0+a.1.val=a.1.val
    omega
  · apply Fin.ext
    rw [leftRep_col,rightRep_col]
    change p+(max (min a.2.val n) p-p)=max (min a.2.val n) p
    omega

def Both {m n p : ℕ} (h : p+2≤n) :=
  {l : Rooted (af m n p h) //
    (∃ a : Rooted (ar m n p h) × Pattern p, rightImage h a=l) ∧
    (∃ b : Rooted (al m n p h) × Pattern p, leftImage h b=l)}

noncomputable def overlapCode {m n p : ℕ} (h : p+2≤n) (x : Both (m:=m) (n:=n) (p:=p) h) :
    Rooted (ai m n p h) × Pattern p × Pattern p :=
  (trim h x.val, (Classical.choose x.property.1).2, (Classical.choose x.property.2).2)

theorem overlapCode_injective {m n p : ℕ} (h : p+2≤n) :
    Function.Injective (overlapCode (m:=m) (n:=n) (p:=p) h) := by
  intro x y he
  let rx := Classical.choose x.property.1
  let ry := Classical.choose y.property.1
  let lx := Classical.choose x.property.2
  let ly := Classical.choose y.property.2
  have hxR : rightImage h rx=x.val := Classical.choose_spec x.property.1
  have hyR : rightImage h ry=y.val := Classical.choose_spec y.property.1
  have hxL : leftImage h lx=x.val := Classical.choose_spec x.property.2
  have hyL : leftImage h ly=y.val := Classical.choose_spec y.property.2
  have hR : rx.2=ry.2 := congrArg (fun z : Rooted (ai m n p h) × Pattern p × Pattern p => z.2.1) he
  have hL : lx.2=ly.2 := congrArg (fun z : Rooted (ai m n p h) × Pattern p × Pattern p => z.2.2) he
  have hC : trim h x.val=trim h y.val := congrArg (fun z : Rooted (ai m n p h) × Pattern p × Pattern p => z.1) he
  let X := x.val.val.val
  let Y := y.val.val.val
  have exR : X=fineBand rx.1.val.val rx.2 := by rw [←rightImage_val h rx,hxR]
  have eyR : Y=fineBand ry.1.val.val rx.2 := by rw [hR,←rightImage_val h ry,hyR]
  have exL : X=leftBand lx.1.val.val lx.2 := by rw [←leftImage_val h lx,hxL]
  have eyL : Y=leftBand ly.1.val.val lx.2 := by rw [hL,←leftImage_val h ly,hyL]
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  change X=Y
  apply orders_reconstruct X Y (rightRep (m:=m+1) (n:=n) (p:=p)) (leftRep (m:=m+1) (n:=n) (p:=p))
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
    exact left_order_same _ _ _ hp
  · intro a b hp
    rw [exL]
    exact left_order_replace _ _ hp
  · intro a b hp
    rw [eyL]
    exact left_order_replace _ _ hp
  · intro a b
    have hh := congrArg (fun z : Rooted (ai m n p h) => z.val.val) hC
    change trimEquiv h X=trimEquiv h Y at hh
    rw [←middle_inside h a,←middle_inside h b,←trim_lt h X,←trim_lt h Y, hh]

theorem rooted_card_eq {m n : ℕ} (a b : Fin m × Fin n) :
    Nat.card (Rooted a)=Nat.card (Rooted b) := by
  have h := (count_rooted a).symm.trans (count_rooted b)
  have hm := Nat.zero_lt_of_lt a.1.isLt
  have hn := Nat.zero_lt_of_lt a.2.isLt
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm hn) h

/-- Certified two-ended inclusion-exclusion when an untouched middle anchor
    exists. H is the number of rooted foldings, R the rooted strip count. -/
instance finitePattern (p : ℕ) : Finite (Pattern p) := by
  unfold Pattern
  infer_instance

theorem rooted_two_end_lower (m n p : ℕ) (h : p+2≤n) :
    2 * (Nat.card (Rooted (ar m n p h)) * Nat.card (Pattern p)) ≤
    Nat.card (Rooted (af m n p h)) +
      Nat.card (Rooted (ai m n p h)) * (Nat.card (Pattern p)*Nat.card (Pattern p)) := by
  have hu := lower_union (rightImage (m:=m) h) (leftImage (m:=m) h)
    (rightImage_inj h) (leftImage_inj h) (overlapCode (m:=m) h) (overlapCode_injective h)
  simp only [Nat.card_prod] at hu
  rw [←rooted_card_eq (ar m n p h) (al m n p h)] at hu
  rw [Nat.two_mul]
  exact hu

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds
