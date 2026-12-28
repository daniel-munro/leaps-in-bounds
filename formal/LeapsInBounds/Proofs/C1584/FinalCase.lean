module
public import LeapsInBounds.Proofs.C1584.Eight
public import LeapsInBounds.Proofs.C1584.Tight

/-! The only possible 29-block design has a sevenfold pair of minima.
The two point links share one of six explicit arrays and use exactly
the same labelling of its points. -/
@[expose] public section
namespace C1584
open Finset LeapsInBounds.CoveringDesign Packed
open LeapsInBounds.Proofs.CoveringDesignSeven (I)

theorem mustPivot {B : Design} (h : IsCovering 15 8 4 B) (size : B.card = 29) : Pivot B := by
  rcases splitCases h size with p|e
  · exact p
  · exact False.elim (noEight Packed.tight h size e)

structure PairCase (k : Fin 6) (x y : Label) (X Y : Design) (r : I → Block) : Prop where
  diff : x ≠ y
  left : Link x X
  right : Link y Y
  first : through X {y} = X ∩ Y
  second : through Y {x} = X ∩ Y
  inj : Function.Injective r
  image : univ.image r = X ∩ Y
  table : (field x y).val.map (column r) = ↑(cols k)

theorem PairCase.count {k : Fin 6} {x y : Label} {X Y : Design} {r : I → Block}
    (p : PairCase k x y X Y r) : (X ∩ Y).card = 7 := by
  rw [← p.image,card_image_of_injective _ p.inj,card_univ,Fintype.card_fin]

theorem PairCase.fixed {k : Fin 6} {x y : Label} {X Y : Design} {r : I → Block}
    (p : PairCase k x y X Y r) (i : Label) (hi : i ∈ field x y) :
    7 ≤ degree X i ∧ 7 ≤ degree Y i →
    (4 ≤ (column r i).card → 8 ≤ degree X i ∧ 8 ≤ degree Y i) := by
  rintro ⟨dx,dy⟩ big
  have a := (mem_sdiff.mp hi).2
  simp only [mem_insert,mem_singleton,not_or] at a
  have xm : degree X y = 7 := by rw [degree,p.first,p.count]
  have ym : degree Y x = 7 := by rw [degree,p.second,p.count]
  constructor
  · by_contra! low
    have c := Packed.tight x X p.left y i p.diff.symm a.1 (Ne.symm a.2) xm (by omega)
    rw [colSize p.inj p.image,← p.first,degree,shared] at big
    exact (by omega : ¬ 4 ≤ mult X y i) big
  · by_contra! low
    have c := Packed.tight y Y p.right x i p.diff a.2 (Ne.symm a.1) ym (by omega)
    rw [colSize p.inj p.image,← p.second,degree,shared] at big
    exact (by omega : ¬ 4 ≤ mult Y x i) big

def ClassGap (k : Fin 6) : Prop :=
  ∀ x y X Y r, PairCase k x y X Y r → 8 ≤ ∑ i : Label, excess (X ∪ Y) i

theorem remaining {B : Design} (h : IsCovering 15 8 4 B) (size : B.card = 29) :
    ∃ k x y X Y r, PairCase k x y X Y r ∧
      (∑ i : Label, demand (missed (X ∪ Y)) i) ≤ 48 ∧
      (∑ i : Label, excess (X ∪ Y) i) ≤ 7 := by
  obtain ⟨x,y,xy,dx,dy,m⟩ := mustPivot h size
  let X := through B {x}
  let Y := through B {y}
  have a : through X {y} = X ∩ Y := (shared B x y).trans (common B x y).symm
  have b : through Y {x} = X ∩ Y := by
    rw [inter_comm]
    exact (shared B y x).trans (common B y x).symm
  have c : (X ∩ Y).card = 7 := by rw [common]; exact m
  obtain ⟨k,r,inj,im,table⟩ := markedClass (linkOf h dx) xy (by rw [degree,a,c])
  have count : (X ∪ Y).card = 23 := by
    have v := card_union_add_card_inter X Y
    change X.card = 15 at dx
    change Y.card = 15 at dy
    omega
  exact ⟨k,x,y,X,Y,r,⟨xy,linkOf h dx,linkOf h dy,a,b,inj,im.trans a,table⟩,
    sixCompletion h size (union_subset (filter_subset _ _) (filter_subset _ _)) count⟩

theorem lower30_of_six (gap : ∀ k, ClassGap k) : LowerBound 15 8 4 30 := by
  intro B h
  by_contra! small
  have size : B.card = 29 := by have := lower29 B h; omega
  obtain ⟨k,x,y,X,Y,r,p,_,le⟩ := remaining h size
  exact (Nat.not_le.mpr (gap k x y X Y r p)) le

theorem lower30_of_excess (gap : ExcessGap) : LowerBound 15 8 4 30 :=
  lower30_of_six fun _ _ _ _ _ _ p =>
    gap _ _ _ _ p.diff p.left p.right p.first p.second p.count

theorem lower30_of_checks (gap : DemandGap) : LowerBound 15 8 4 30 :=
  lower30_of_excess (toExcess gap)

end C1584
