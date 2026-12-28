import LeapsInBounds.Proofs.Geo.Relabel
import LeapsInBounds.Proofs.Geo.Shared
import LeapsInBounds.Proofs.Geo.Application

/-! A single-side representation theorem suffices. Both sides keep the
same label map, but can choose their own row order and packed index. -/
namespace C1584.Geo
open Finset Matrix StarTable.ClassThree
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxHeartbeats 1500000

variable {k : Fin 6} {x y : Label} {X Y : Design} {r : I → Block} {s : J → Block}
    {c : Ctr → Label} {a : StarTable.Rows} {z : Ctr} {p q : Nat}

theorem Aligned.symm (h : Aligned k x y r c) : Aligned k y x r c := by
  have sw : field y x = field x y := by unfold field; rw [Finset.pair_comm]
  exact ⟨by rw [sw]; exact h.order⟩

def CoversSide (a : StarTable.Rows) (p : Nat) (c : Ctr → Label) (z : Ctr) (X : Design) :=
  ∀ b ∈ X, c z ∈ b → ∃ u ∈ a, ∀ i : V, c (z.succAbove i) ∈ b →
    (StarTable.col u i).testBit p = true

theorem sideCover (h : Scan.Side x y X r) (e : Aligned k x y r c)
    (im : univ.image s = X \ through X {y})
    (common : ∀ i : I, StarTable.Matches a p z (traceCode k) i.val)
    (own : ∀ i : J, StarTable.Matches a p z (fun j => privateCode s (c j)) i.val) :
    CoversSide a p c z X := by
  intro b hb hz
  by_cases hy : b ∈ through X {y}
  · rw [← h.im] at hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨u,hu,m⟩ := common i ((e.bit z i).mpr hz)
    exact ⟨u,hu,fun j hj => m j ((e.bit _ i).mpr hj)⟩
  have hp : b ∈ univ.image s := im.symm ▸ mem_sdiff.mpr ⟨hb,hy⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨u,hu,m⟩ := own i ((privateBit s _ i).mpr hz)
  exact ⟨u,hu,fun j hj => m j ((privateBit s _ i).mpr hj)⟩

theorem completeOfCovers (e : Aligned k x y r c)
    (left : CoversSide a p c z X) (right : CoversSide a q c z Y) :
    StarTable.completeFor a p q (slice (missed (X ∪ Y)) (c z) (c ∘ z.succAbove)) := by
  intro i j l ij il jl mp mq
  let T : Finset V := {i,j,l}
  let f := c ∘ z.succAbove
  have sz : T.card = 3 := by
    rw [show T = {i,j,l} from rfl,card_insert_of_notMem (by simp [ij,il]),card_pair jl]
  have away : c z ∉ T.image f := by
    intro hm
    obtain ⟨u,_,he⟩ := mem_image.mp hm
    exact e.skip_ne z u he
  have four : (insert (c z) (T.image f)).card = 4 := by
    rw [card_insert_of_notMem away,card_image_of_injective _ (e.skip_inj z),sz]
  refine mem_filter.mpr ⟨mem_univ _,sz,mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,four⟩,?_⟩⟩
  rintro ⟨b,hb,sub⟩
  have bad {W : Design} {n : Nat} (hw : b ∈ W) (cv : CoversSide a n c z W)
      (miss : StarTable.misses a n i j l) : False := by
    obtain ⟨u,hu,m⟩ := cv b hw (sub (mem_insert_self _ _))
    have hit (v : V) (hv : v ∈ T) := m v (sub (mem_insert_of_mem (mem_image_of_mem f hv)))
    exact miss ⟨u,hu,⟨hit i (by simp [T]),hit j (by simp [T])⟩,hit l (by simp [T])⟩
  exact (mem_union.mp hb).elim (fun hx => bad hx left mp) (fun hy => bad hy right mq)

def PrivateThree : Prop :=
  ∀ x y X r c, Scan.Side x y X r → Aligned 2 x y r c →
    ∃ s : J → Block, univ.image s = X \ through X {y} ∧
      StarTable.FitsPrivate (fun j => privateCode s (c j))

theorem fitsThree_of_private (sides : PrivateThree) : FitsThree := by
  intro x y X Y r h
  obtain ⟨c,e⟩ := relabel h
  have a : Scan.Side x y X r := ⟨h.left,h.diff,h.inj,h.image.trans h.first.symm⟩
  have b : Scan.Side y x Y r := ⟨h.right,h.diff.symm,h.inj,h.image.trans h.second.symm⟩
  obtain ⟨s,hs,us⟩ := sides _ _ _ _ _ a e
  obtain ⟨t,ht,ut⟩ := sides _ _ _ _ _ b e.symm
  refine ⟨c,e.inj,fun z => ?_⟩
  obtain ⟨p,hp,mp⟩ := us z
  obtain ⟨q,hq,mq⟩ := ut z
  exact ⟨_,e.skip_inj z,e.skip_ne z,p,hp,q,hq,completeOfCovers e
    (sideCover a e hs (StarTable.matchesShared z p hp) mp)
    (sideCover b e.symm ht (StarTable.matchesShared z q hq) mq)⟩

end C1584.Geo
