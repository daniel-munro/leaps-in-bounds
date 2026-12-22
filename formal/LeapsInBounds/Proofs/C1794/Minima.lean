module

public import LeapsInBounds.Proofs.C1794.Incidence

/-! In a hypothetical 27-block covering, the supports of all other
minimum points in any minimum link are unique. -/
@[expose] public section
open Finset LeapsInBounds.CoveringDesign
namespace C1794

def minima (B : Design) : Block := univ.filter fun i => degree B i = 14

theorem min_iff {B : Design} {x : Label} : x ∈ minima B ↔ degree B x = 14 := by
  simp [minima]

theorem many_min {B : Design} (h : IsCovering 17 9 4 B) (n : B.card ≤ 27) :
    12 ≤ (minima B).card := by
  let H := univ \ minima B
  have hd : ∀ x ∈ H, 15 ≤ degree B x := by
    intro x hx
    have nx := mt min_iff.mpr (mem_sdiff.mp hx).2
    have dx : 14 ≤ degree B x := points h _ (card_singleton x)
    omega
  have m := sum_le_sum hd
  rw [sum_const, Nat.nsmul_eq_mul] at m
  have a : H.card + (minima B).card = 17 := by
    unfold H
    rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]
  have b := sum_sdiff (f:=degree B) (subset_univ (minima B))
  rw [totalDegree h, sum_congr rfl (show ∀ i ∈ minima B, degree B i = 14 from
    fun _ hi => min_iff.mp hi), sum_const, Nat.nsmul_eq_mul] at b
  change (∑ i ∈ H, degree B i) + _ = _ at b
  omega

theorem exact_mult {B : Design} (h : IsCovering 17 9 4 B) {x y : Label}
    (hx : x ∈ minima B) (xy : x ≠ y) : mult B x y = 7 := by
  have lo : ∀ j ∈ univ \ ({x} : Block), 7 ≤ (through B (insert j {x})).card := by
    intro j hj
    exact pairs h _ (card_pair (by simpa using (mem_sdiff.mp hj).2))
  unfold mult
  rw [pair_comm]
  symm
  apply (sum_eq_sum_iff_of_le lo).mp _ y (by simp [Ne.symm xy])
  rw [extensionSum h, sum_const, card_sdiff_of_subset (subset_univ _),
    card_singleton, card_univ, Fintype.card_fin]
  change 16*7 = degree B x * 8
  rw [min_iff.mp hx]

theorem double_support (B : Design) (x y : Label) :
    through B {x} ∩ through B {y} = through B {x,y} := by
  ext b
  simp only [through,mem_inter,mem_filter,insert_subset_iff,singleton_subset_iff]
  tauto

/-- If the two supports coincide in the link at x, the union of the
three sets of incident blocks has at least 28 elements. -/
theorem unique_in_link {B : Design} (h : IsCovering 17 9 4 B) (n : B.card ≤ 27)
    {x y z : Label} (hx : x ∈ minima B) (hy : y ∈ minima B)
    (xy : x ≠ y) (_xz : x ≠ z) (eq : through B {x,y} = through B {x,z}) : y = z := by
  by_contra yz
  let X := through B {x}
  let Y := through B {y}
  let Z := through B {z}
  have a : X.card = 14 := min_iff.mp hx
  have b : Y.card = 14 := min_iff.mp hy
  have c : 14 ≤ Z.card := points h _ (card_singleton z)
  have d : (X ∩ Y).card = 7 := by rw [double_support]; exact exact_mult h hx xy
  have e : (Y ∩ Z).card = 7 := by rw [double_support]; exact exact_mult h hy yz
  have incl : X ∩ Z ⊆ Y := by
    rw [double_support, ← eq, ← double_support]
    exact inter_subset_right
  have uni : (X ∪ Y) ∩ Z = Y ∩ Z := by
    ext t
    simp only [mem_inter,mem_union]
    have hi : t ∈ X → t ∈ Z → t ∈ Y := fun u v => incl (mem_inter.mpr ⟨u,v⟩)
    tauto
  have card := card_union_add_card_inter X Y
  have card' := card_union_add_card_inter (X ∪ Y) Z
  rw [uni] at card'
  have sub (i : Label) : through B {i} ⊆ B := filter_subset _ _
  have size : (X ∪ Y ∪ Z).card ≤ 27 :=
    (card_le_card (union_subset (union_subset (sub x) (sub y)) (sub z))).trans n
  omega

end C1794
