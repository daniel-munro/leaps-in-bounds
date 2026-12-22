module
public import LeapsInBounds.Proofs.C1794.Traces

/-! Split a link at two identical columns. A records the seven positions
through both points, B the seven positions through neither. -/
@[expose] public section
namespace C1794
open Finset

def part (S : Matrix) (e : Ordinary ↪ Point) (a : Pos ↪ Row) : Traces :=
  fun i => univ.filter fun k => a k ∈ S (e i)

theorem part_map (S : Matrix) (e : Ordinary ↪ Point) (a : Pos ↪ Row) (i : Ordinary) :
    (part S e a i).map a = S (e i) ∩ univ.map a := by
  change (univ.filter ((fun r => r ∈ S (e i)) ∘ a)).map a = _
  rw [← filter_map]
  ext
  simp [and_comm]

theorem fibre_map {S : Matrix} {e : Ordinary ↪ Point} {a : Pos ↪ Row} (r : Pos) :
    (fibre (part S e a) r).map e = row S (a r) ∩ univ.map e := by
  simp only [fibre,part,mem_filter,mem_univ,true_and]
  change (univ.filter ((fun i => a r ∈ S i) ∘ e)).map e = _
  rw [← filter_map]
  ext
  simp [row,and_comm]

theorem parts_count {S : Matrix} {e : Ordinary ↪ Point} {a b : Pos ↪ Row}
    {V : Col} (ha : univ.map a = V) (hb : univ.map b = univ \ V) (i j : Ordinary) :
    multL S (e i) (e j) =
    (part S e a i ∩ part S e a j).card + (part S e b i ∩ part S e b j).card := by
  rw [← card_map (f:=a),← card_map (f:=b),map_inter,map_inter,part_map,part_map,
    part_map,part_map,ha,hb]
  have side (W : Col) : (S (e i) ∩ W) ∩ (S (e j) ∩ W) = (S (e i) ∩ S (e j)) ∩ W := by
    ext; simp only [mem_inter]; tauto
  have eq : (S (e i) ∩ S (e j)) ∩ (univ \ V) = (S (e i) ∩ S (e j)) \ V := by
    ext; simp [and_assoc]
  rw [side,side,eq,card_inter_add_card_sdiff]
  rfl

theorem away {x y : Point} {e : Ordinary ↪ Point}
    (he : univ.map e = univ \ {x,y}) (i : Ordinary) : x ≠ e i ∧ y ≠ e i := by
  have m := (mem_map' e).mpr (mem_univ i)
  rw [he] at m
  simpa [ne_comm] using (mem_sdiff.mp m).2

namespace Link
variable {S : Matrix} (h : Link S) {x y : Point} (xy : x ≠ y) (tw : S x = S y)
  {e : Ordinary ↪ Point} (he : univ.map e = univ \ {x,y})
  {a b : Pos ↪ Row} (ha : univ.map a = S x) (hb : univ.map b = univ \ S x)
include h xy tw

theorem twin_meets {z : Point} (xz : x ≠ z) (yz : y ≠ z) : multL S x z = 3 := by
  have u := h.budget (show x ∉ ({y,z} : Finset Point) by simp [xy,xz])
  rw [sum_insert (by simpa using yz : y ∉ ({z} : Finset Point)),sum_singleton] at u
  have eq : extra S x y = 4 := by simp [extra,multL,tw,h.weight]
  have := h.pair_eq x z
  omega

include he ha in
theorem frame : Frame (part S e a) := by
  have wt (i : Ordinary) : (part S e a i).card = 3 := by
    rw [← card_map (f:=a),part_map,ha,inter_comm]
    exact h.twin_meets xy tw (away he i).1 (away he i).2
  refine ⟨wt,?_,?_⟩
  · intro r
    have m := (mem_map' a).mpr (mem_univ r)
    rw [ha] at m
    have sub : ({x,y} : Finset Point) ⊆ row S (a r) :=
      insert_subset_iff.mpr ⟨row_iff.mpr m,singleton_subset_iff.mpr (row_iff.mpr (tw ▸ m))⟩
    have eq : row S (a r) ∩ (univ \ {x,y}) = row S (a r) \ {x,y} := by ext; simp
    rw [← card_map (f:=e),fibre_map,he,eq,card_sdiff_of_subset sub,h.balance,card_pair xy]
  · intro i j
    by_cases ij : i = j
    · simp [ij,wt]
    obtain ⟨r,hr,hi,hj⟩ := h.triple x (e i) (e j) (away he i).1 (away he j).1 (e.injective.ne ij)
    rw [← ha] at hr
    obtain ⟨p,_,rfl⟩ := mem_map.mp hr
    exact card_pos.mpr ⟨p,by simp [part,hi,hj]⟩

include he hb in
theorem back_weight (i : Ordinary) : (part S e b i).card = 4 := by
  have eq : S (e i) ∩ (univ \ S x) = S (e i) \ S x := by ext; simp
  rw [← card_map (f:=b),part_map,hb,eq,card_sdiff,h.weight,
    show (S x ∩ S (e i)).card = 3 from h.twin_meets xy tw (away he i).1 (away he i).2]

include he hb in
theorem back_freq (r : Pos) : (fibre (part S e b) r).card = 8 := by
  have m := (mem_map' b).mpr (mem_univ r)
  rw [hb] at m
  have no := (mem_sdiff.mp m).2
  have eq : row S (b r) ∩ (univ \ {x,y}) = row S (b r) := by
    apply inter_eq_left.mpr
    intro i hi
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact no (row_iff.mp hi)
    · exact no (tw.symm ▸ row_iff.mp hi)
  rw [← card_map (f:=e),fibre_map,he,eq,h.balance]

end Link
end C1794
