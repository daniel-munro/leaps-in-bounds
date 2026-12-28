module
public import LeapsInBounds.Proofs.C1584.Common

/-! Mark a second point on a 7-row pair covering. If it has weight
at least four, put its rows first and record all other columns. -/
@[expose] public section
namespace C1584.Packed
open Finset LeapsInBounds.Proofs.CoveringDesignSeven
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

abbrev Key := Fin 4
def front (k : Key) : List I := if k = 1 then [0,1,2,3,4] else [0,1,2,3]
def forms : Key → List (List ℕ)
  | 0 => [[49, 49, 82, 82, 100, 100, 7, 73, 73, 42, 28, 62], [49, 49, 82, 82, 100, 100, 23, 73, 73, 42, 28, 46], [49, 49, 82, 82, 100, 100, 7, 73, 73, 42, 60, 30], [49, 49, 82, 82, 100, 116, 7, 73, 73, 42, 28, 46], [49, 49, 82, 82, 100, 100, 7, 73, 89, 42, 28, 46]]
  | 1 => [[97, 97, 38, 38, 74, 74, 13, 19, 84, 84, 56, 57]]
  | 2 => [[49, 49, 82, 82, 100, 101, 71, 73, 42, 42, 28, 28], [49, 113, 82, 82, 100, 101, 7, 73, 42, 42, 28, 28], [49, 49, 82, 82, 100, 101, 7, 73, 42, 42, 28, 92], [49, 49, 82, 82, 100, 101, 7, 73, 42, 106, 28, 28]]
  | 3 => [[49, 49, 82, 82, 100, 69, 38, 104, 43, 75, 28, 28]]

def markRoutes : List (Key × (I → I)) := [
    (0,vec 0 4 5 6 3 1 2),
    (0,vec 4 0 5 6 1 3 2),
    (0,vec 4 5 0 6 1 2 3),
    (1,vec 5 1 2 6 0 3 4),
    (2,vec 1 3 5 4 6 2 0),
    (2,vec 1 4 6 5 3 0 2),
    (2,vec 3 4 2 1 5 6 0),
    (2,vec 4 1 6 3 2 5 0),
    (2,vec 4 2 3 0 5 1 6),
    (2,vec 4 5 0 1 6 3 2),
    (2,vec 4 5 0 6 1 2 3),
    (2,vec 5 1 3 4 0 6 2),
    (3,vec 4 2 3 5 0 6 1),
    (3,vec 4 5 0 2 3 6 1),
    (3,vec 4 5 0 6 1 2 3)]

theorem routesHeavy : ∀ j : Fin 6, ∀ c ∈ cols j, 4 ≤ c.card →
    ∃ t ∈ markRoutes, (univ : Col).image t.2 = univ ∧
      c.image t.2 = (front t.1).toFinset ∧
      ∃ w ∈ forms t.1, (((cols j).erase c).map (fun a => a.image t.2)).Perm (w.map decode) := by
  decide +kernel

def area (x y z : Label) : Block := (field x y).erase z

structure Heavy (x y z : Label) (X : Design) (k : Key) (r : I → Block) (w : List ℕ) : Prop where
  inj : Function.Injective r
  im : univ.image r = through X {y}
  common : column r z = (front k).toFinset
  form : w ∈ forms k
  cols : (area x y z).val.map (column r) = ↑(w.map decode)

theorem heavyOf {x y z : Label} {X : Design} (l : C1584.Link x X)
    (xy : x ≠ y) (hz : z ∈ field x y) (dy : degree X y = 7) (big : 4 ≤ mult X y z) :
    ∃ k r w, Heavy x y z X k r w := by
  obtain ⟨j,r,inj,im,h⟩ := markedClass l xy dy
  have mem : column r z ∈ cols j := by
    have a : column r z ∈ (field x y).val.map (column r) := Multiset.mem_map.mpr ⟨z,hz,rfl⟩
    rwa [h,Multiset.mem_coe] at a
  have size : 4 ≤ (column r z).card := by
    rw [colSize inj im,degree,shared]
    exact big
  obtain ⟨⟨k,m⟩,_,all,hm,w,hw,perm⟩ := routesHeavy j _ mem size
  have onto : Function.Surjective m := by
    intro i
    obtain ⟨s,_,hs⟩ := mem_image.mp (show i ∈ univ.image m by rw [all]; exact mem_univ _)
    exact ⟨s,hs⟩
  let e := Equiv.ofBijective m ((Fintype.bijective_iff_surjective_and_card m).mpr ⟨onto,rfl⟩)
  refine ⟨k,r ∘ e.symm,w,inj.comp e.symm.injective,?_,?_,hw,?_⟩
  · rw [← image_image,image_univ_of_surjective e.symm.surjective,im]
  · rw [← mapColumn,map_eq_image]
    exact hm
  · have eq : (area x y z).val.map (column r) = ↑((cols j).erase (column r z)) := by
      rw [area,erase_val,Multiset.map_erase_of_mem _ _ (show z ∈ (field x y).val from hz),h,
        Multiset.coe_erase]
    have a := congrArg (Multiset.map (fun v : Col => v.map e.toEmbedding)) eq
    rw [Multiset.map_map,Multiset.map_coe] at a
    simp only [Function.comp_def,mapColumn] at a
    refine a.trans ?_
    apply Multiset.coe_eq_coe.mpr
    simp only [map_eq_image]
    exact perm

end C1584.Packed
