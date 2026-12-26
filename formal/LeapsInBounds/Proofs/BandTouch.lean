module
public import LeapsInBounds.Proofs.BandTouchRotate

/-! The missing adjacent disjoint packets case (residual width two).
Cut both cyclic image representatives at the entry of the left packet in
row zero, which is a singleton parent in the right image. -/
@[expose] public section
namespace LeapsInBounds.Proofs.BoundaryBand.TwoEnds
open LeapsInBounds.Folding
open LeapsInBounds.Proofs.BoundaryBand
open LeapsInBounds.Proofs.MapFoldingBlocks
set_option maxHeartbeats 4000000

theorem minChild_exists {m n p : ℕ} (l : Fold m (n+1)) (u : Pattern p)
    (a : Fin m × Fin (n+1)) :
    ∃ b : Fin m × Fin (n+p+1), bandParent b=a ∧
      ∀ c, bandParent c=a → (fineBand l.val u b).val≤(fineBand l.val u c).val := by
  classical
  let S := (Finset.univ : Finset (Fin m × Fin (n+p+1))).filter (fun x => bandParent x=a)
  have hs : S.Nonempty := ⟨keep a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,keep_parent _⟩⟩
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image S (fun x => (fineBand l.val u x).val) hs
  refine ⟨b,(Finset.mem_filter.mp hb).2,?_⟩
  intro c hc
  exact hmin c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)

noncomputable def minChild {m n p : ℕ} (l : Fold m (n+1)) (u : Pattern p)
    (a : Fin m × Fin (n+1)) : Fin m × Fin (n+p+1) :=
  Classical.choose (minChild_exists l u a)

theorem minChild_parent {m n p : ℕ} (l : Fold m (n+1)) (u : Pattern p)
    (a : Fin m × Fin (n+1)) : bandParent (minChild l u a)=a :=
  (Classical.choose_spec (minChild_exists l u a)).1

theorem minChild_min {m n p : ℕ} (l : Fold m (n+1)) (u : Pattern p)
    (a : Fin m × Fin (n+1)) (c : Fin m × Fin (n+p+1))
    (hc : bandParent c=bandParent (minChild l u a)) :
    (fineBand l.val u (minChild l u a)).val≤(fineBand l.val u c).val := by
  rw [minChild_parent] at hc
  exact (Classical.choose_spec (minChild_exists l u a)).2 c hc

noncomputable def leftBandFold {m n p : ℕ} (l : Fold m (n+1)) (u : Pattern p) :
    Fold m (n+p+1) := flipFold (bandFold (flipFold l) u)

noncomputable def rb {m n p : ℕ} (hn : 0<n)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) : Rooted (origin m n) × Pattern p :=
  Classical.choose x.property.1

noncomputable def lb {m n p : ℕ} (hn : 0<n)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) : Rooted (lastAnchor m n) × Pattern p :=
  Classical.choose x.property.2

theorem rb_spec {m n p : ℕ} (hn : 0<n)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) :
    (bandFold (rb hn x).1.val (rb hn x).2)=x.val.val := by
  exact congrArg Subtype.val (Classical.choose_spec x.property.1)

theorem lb_spec {m n p : ℕ} (hn : 0<n)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) :
    normalize (origin m (n+p)) (leftBandFold (lb hn x).1.val (lb hn x).2)=x.val :=
  Classical.choose_spec x.property.2

noncomputable def leftEntry {m n p : ℕ} (hn : 0<n)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) : Fin (m+1) × Fin (n+p+1) :=
  flipCell (m+1) (n+p+1) (minChild (flipFold (lb hn x).1.val) (lb hn x).2 (lastAnchor m n))

theorem leftEntry_row {m n p : ℕ} (hn : 0<n)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) :
    (leftEntry hn x).1=0 := by
  have hp := congrArg Prod.fst (minChild_parent (flipFold (lb hn x).1.val) (lb hn x).2 (lastAnchor m n))
  exact hp

theorem leftEntry_col {m n p : ℕ} (hn : 0<n)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) :
    (leftEntry hn x).2.val≤p := by
  let t := minChild (flipFold (lb hn x).1.val) (lb hn x).2 (lastAnchor m n)
  have hp := congrArg (fun a : Fin (m+1) × Fin (n+1) => a.2.val)
    (minChild_parent (flipFold (lb hn x).1.val) (lb hn x).2 (lastAnchor m n))
  change min t.2.val n=n at hp
  have ht := t.2.isLt
  change (flipCell (m+1) (n+p+1) t).2.val≤p
  rw [flip_col]
  omega

noncomputable def touchCanonical {m n p : ℕ} (hn : 0<n)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) : Fold (m+1) (n+p+1) :=
  (normalize (leftEntry hn x) x.val.val).val

noncomputable def touchRightBase {m n p : ℕ} (hn : 0<n)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) : Fold (m+1) (n+1) :=
  (normalize (bandParent (leftEntry hn x)) (rb hn x).1.val).val

theorem touch_right_repr {m n p : ℕ} (hn : 0<n) (h : n=p+1)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) :
    (touchCanonical hn x).val = fineBand (touchRightBase hn x).val (rb hn x).2 := by
  have hb : (leftEntry hn x).2.val<n := by have := leftEntry_col hn x; omega
  have hcut := fineBand_cut_parent (rb hn x).1.val (rb hn x).2 (leftEntry hn x)
    (singleton_band_min _ _ _ hb)
  rw [rb_spec hn x] at hcut
  exact hcut

noncomputable def touchLeftRefBase {m n p : ℕ} (hn : 0<n)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) : Rooted (lastAnchor m n) :=
  normalize (lastAnchor m n) (flipFold (lb hn x).1.val)

theorem touch_left_repr {m n p : ℕ} (hn : 0<n)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) :
    touchCanonical hn x = flipFold (bandFold (touchLeftRefBase hn x).val (lb hn x).2) := by
  let l := flipFold (lb hn x).1.val
  let u := (lb hn x).2
  let t := minChild l u (lastAnchor m n)
  have hcut := fineBand_cut_parent l u t (minChild_min l u (lastAnchor m n))
  rw [minChild_parent] at hcut
  have hh : (normalize t (bandFold l u)).val=bandFold (touchLeftRefBase hn x).val u :=
    Subtype.ext hcut
  unfold touchCanonical
  rw [←lb_spec hn x,normalize_twice]
  change (normalize (flipCell (m+1) (n+p+1) t) (flipFold (bandFold l u))).val=_
  rw [reflect_normalize,flip_twice,hh]

noncomputable def touchLeftBase {m n p : ℕ} (hn : 0<n)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) : Fold (m+1) (n+1) :=
  flipFold (touchLeftRefBase hn x).val

theorem touch_left_repr' {m n p : ℕ} (hn : 0<n)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) :
    (touchCanonical hn x).val=leftBand (touchLeftBase hn x).val (lb hn x).2 := by
  rw [touch_left_repr]
  unfold touchLeftBase leftBand
  have hh := congrArg Subtype.val (flipFold_twice (touchLeftRefBase hn x).val)
  change (flipCell _ _).trans (fineBand (touchLeftRefBase hn x).val.val (lb hn x).2)=
    (flipCell _ _).trans (fineBand (flipFold (flipFold (touchLeftRefBase hn x).val)).val (lb hn x).2)
  rw [hh]

def touchEmbed {m n p : ℕ} (h : n=p+1) : Fin (m+1) × Fin 2 ↪ Fin (m+1) × Fin (n+p+1) :=
  embedCell 0 p (by omega) (by omega)

noncomputable def touchCoreFold {m n p : ℕ} (h : n=p+1)
    (l : Fold (m+1) (n+p+1)) : Fold (m+1) 2 :=
  ⟨restrictEquiv 0 p (by omega) (by omega) l.val,
    isFolding_restrict (r:=m+1) (s:=2) 0 p (by omega) (by omega) l.property⟩

theorem touchCore_lt {m n p : ℕ} (h : n=p+1)
    (l : Fold (m+1) (n+p+1)) (a b : Fin (m+1) × Fin 2) :
    ((touchCoreFold h l).val a).val < ((touchCoreFold h l).val b).val ↔
      (l.val (touchEmbed h a)).val < (l.val (touchEmbed h b)).val :=
  restrict_lt_general 0 p _ _ l.val a b

theorem touchCore_first {m n p : ℕ} (hn : 0<n) (h : n=p+1)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn)
    (a : Fin (m+1) × Fin 2) (ha : a≠origin m 1) :
    ((touchCanonical hn x).val (touchEmbed h (origin m 1))).val <
      ((touchCanonical hn x).val (touchEmbed h a)).val := by
  let f := (touchLeftRefBase hn x).val.val
  let u := (lb hn x).2
  let B := flipCell (m+1) (n+p+1) (touchEmbed h (origin m 1))
  let A := flipCell (m+1) (n+p+1) (touchEmbed h a)
  have hB : bandParent B=lastAnchor m n := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change min (flipCell (m+1) (n+p+1) (touchEmbed h (origin m 1))).2.val n=n
      rw [flip_col]
      change min (n+p+1-(p+0+1)) n=n
      omega
  have hA : bandParent A≠lastAnchor m n := by
    intro he
    have hr := congrArg Prod.fst he
    have hc := congrArg (fun b : Fin (m+1) × Fin (n+1) => b.2.val) he
    change ⟨0+a.1.val,by have := a.1.isLt; omega⟩=(0 : Fin (m+1)) at hr
    change min (flipCell (m+1) (n+p+1) (touchEmbed h a)).2.val n=n at hc
    rw [flip_col] at hc
    change min (n+p+1-(p+a.2.val+1)) n=n at hc
    apply ha
    apply Prod.ext
    · apply Fin.ext
      change a.1.val=0
      simpa only [Fin.val_mk,Nat.zero_add,Fin.val_zero] using congrArg Fin.val hr
    · apply Fin.ext
      have ha2 := a.2.isLt
      change a.2.val=0
      omega
  have hba : bandParent B≠bandParent A := fun he => hA (he.symm.trans hB)
  have hz : (f (bandParent B)).val=0 := by rw [hB]; exact (touchLeftRefBase hn x).property
  have hpos : 0<(f (bandParent A)).val := by
    by_contra hnz
    have he : f (bandParent A)=f (bandParent B) := Fin.ext (by omega)
    exact hba (f.injective he).symm
  rw [touch_left_repr]
  change (fineBand f u B).val < (fineBand f u A).val
  rw [band_crossBlock_order f u hba,hz]
  exact hpos

noncomputable def touchCore {m n p : ℕ} (hn : 0<n) (h : n=p+1)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) : Rooted (origin m 1) := by
  let f := touchCoreFold h (touchCanonical hn x)
  refine ⟨f,?_⟩
  by_contra he
  let b := f.val.symm ⟨0,Nat.zero_lt_of_lt (f.val (origin m 1)).isLt⟩
  have hb : (f.val b).val<(f.val (origin m 1)).val := by
    simp only [b,Equiv.apply_symm_apply]
    exact Nat.pos_of_ne_zero he
  have hne : b≠origin m 1 := fun hh => by rw [hh] at hb; omega
  have hc := (touchCore_lt h (touchCanonical hn x) b (origin m 1)).mp hb
  exact (Nat.lt_asymm hc (touchCore_first hn h x b hne))

def touchMiddle {m n p : ℕ} (h : n=p+1)
    (a : Fin (m+1) × Fin (n+p+1)) : Fin (m+1) × Fin 2 :=
  (a.1,⟨max (min a.2.val n) p-p,by omega⟩)

theorem touch_middle_eq {m n p : ℕ} (h : n=p+1)
    (a : Fin (m+1) × Fin (n+p+1)) :
    touchEmbed h (touchMiddle h a)=leftRep (n:=n) (rightRep (n:=n) a) := by
  apply Prod.ext
  · rw [leftRep_row,rightRep_row]
    apply Fin.ext
    change 0+a.1.val=a.1.val
    omega
  · apply Fin.ext
    rw [leftRep_col,rightRep_col]
    change p+(max (min a.2.val n) p-p)=max (min a.2.val n) p
    omega

noncomputable def touchCode {m n p : ℕ} (hn : 0<n) (h : n=p+1)
    (x : BothCyclic (m:=m) (n:=n) (p:=p) hn) :
    Rooted (origin m 1) × Pattern p × Pattern p :=
  (touchCore hn h x,(rb hn x).2,(lb hn x).2)

theorem touchCode_inj {m n p : ℕ} (hn : 0<n) (h : n=p+1) :
    Function.Injective (touchCode (m:=m) (n:=n) (p:=p) hn h) := by
  intro x y he
  let X := touchCanonical hn x
  let Y := touchCanonical hn y
  have hR : (rb hn x).2=(rb hn y).2 := congrArg (fun z => z.2.1) he
  have hL : (lb hn x).2=(lb hn y).2 := congrArg (fun z => z.2.2) he
  have hC : touchCoreFold h X=touchCoreFold h Y := congrArg
    (fun z : Rooted (origin m 1) × Pattern p × Pattern p => z.1.val) he
  have exR : X.val=fineBand (touchRightBase hn x).val (rb hn x).2 := touch_right_repr hn h x
  have eyR : Y.val=fineBand (touchRightBase hn y).val (rb hn x).2 := by
    rw [hR]; exact touch_right_repr hn h y
  have exL : X.val=leftBand (touchLeftBase hn x).val (lb hn x).2 := touch_left_repr' hn x
  have eyL : Y.val=leftBand (touchLeftBase hn y).val (lb hn x).2 := by
    rw [hL]; exact touch_left_repr' hn y
  have hXY : X=Y := by
    apply Subtype.ext
    apply orders_reconstruct X.val Y.val (rightRep (m:=m+1) (n:=n) (p:=p)) (leftRep (m:=m+1) (n:=n) (p:=p))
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
      rw [←touch_middle_eq h a,←touch_middle_eq h b,
        ←touchCore_lt h X,←touchCore_lt h Y,hC]
  have hh := congrArg (normalize (origin m (n+p))) hXY
  apply Subtype.ext
  unfold X Y touchCanonical at hh
  simpa only [normalize_twice,normalize_rooted] using hh

theorem H_touch (m n p : ℕ) (hn : 0<n) (h : n=p+1) :
    2*(H m n*H 0 (p+1))≤H m (n+p)+H m 1*(H 0 (p+1)*H 0 (p+1)) := by
  have hb := lower_union (rootedBand (m:=m) (n:=n) (p:=p) hn)
    (leftCyclic (m:=m) (n:=n) (p:=p) hn)
    (rootedBand_injective hn) (leftCyclic_inj hn) (touchCode hn h) (touchCode_inj hn h)
  simp only [Nat.card_prod] at hb
  rw [rooted_card_eq (lastAnchor m n) (origin m n)] at hb
  rw [Nat.two_mul]
  exact hb

theorem H_disjoint_general (m n p : ℕ) (h : p+1≤n) :
    2*(H m n*H 0 (p+1))≤H m (n+p)+H m (n-p)*(H 0 (p+1)*H 0 (p+1)) := by
  by_cases ht : n=p+1
  · have hh : n-p=1 := by omega
    rw [hh]
    exact H_touch m n p (by omega) ht
  · exact H_disjoint m n p (by omega)

theorem H_disjoint_general_from (m n p L U R T : ℕ) (h : p+1≤n)
    (hl : L≤H m n) (hu : H m (n-p)≤U) (hr : H 0 (p+1)=R)
    (hnum : T+U*(R*R)≤2*(L*R)) : T≤H m (n+p) := by
  have hb := H_disjoint_general m n p h
  rw [hr] at hb
  have h1 := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right R hl)
  have h2 := Nat.mul_le_mul_right (R*R) hu
  have h3 := hnum.trans (h1.trans (hb.trans (Nat.add_le_add_left h2 _)))
  omega

end LeapsInBounds.Proofs.BoundaryBand.TwoEnds
