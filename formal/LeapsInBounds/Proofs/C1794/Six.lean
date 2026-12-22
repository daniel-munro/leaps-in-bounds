module

public import LeapsInBounds.Proofs.C1794.Rows

/-! If two points meet six times, their two private rows must
intersect in at least six positions, contradicting the row bound. -/
@[expose] public section
namespace C1794.Link
open Finset

variable {S : Matrix} (h : Link S)
include h

theorem no_six (x y : Point) : multL S x y ≠ 6 := by
  intro six
  have xy : x ≠ y := by rintro rfl; simp [multL,h.weight] at six
  let C := S x ∩ S y
  let P := univ \ ({x,y} : Finset Point)
  have n : P.card = 14 := by unfold P; rw [card_univ_sdiff,card_pair xy,Fintype.card_fin]
  have diff (i j : Point) (q : multL S i j = 6) : (S i \ S j).card = 1 := by
    have a := card_sdiff_add_card_inter (S i) (S j)
    rw [h.weight,show (S i ∩ S j).card = 6 from q] at a
    omega
  obtain ⟨r,hr⟩ := card_eq_one.mp (diff x y six)
  obtain ⟨s,hs⟩ := card_eq_one.mp (diff y x ((mc S y x).trans six))
  have rs : r ≠ s := by
    intro eq
    have rmem : r ∈ S x \ S y := by rw [hr]; exact mem_singleton_self r
    have smem : s ∈ S y \ S x := by rw [hs]; exact mem_singleton_self s
    exact (mem_sdiff.mp rmem).2 (eq.symm ▸ (mem_sdiff.mp smem).1)
  have private_bound (u v i : Point) (j : Row) (hu : u ≠ i)
      (p : S u \ S v = {j}) :
      3 ≤ (S i ∩ (S u ∩ S v)).card + (if i ∈ row S j then 1 else 0) := by
    have sub : S i ∩ S u ⊆ (S i ∩ (S u ∩ S v)) ∪ (S i ∩ {j}) := by
      intro a ha
      obtain ⟨ai,au⟩ := mem_inter.mp ha
      by_cases av : a ∈ S v
      · exact mem_union.mpr (.inl (mem_inter.mpr ⟨ai,mem_inter.mpr ⟨au,av⟩⟩))
      · have bit : a ∈ ({j} : Col) := p ▸ (show a ∈ S u \ S v from mem_sdiff.mpr ⟨au,av⟩)
        exact mem_union.mpr (.inr (mem_inter.mpr ⟨ai,bit⟩))
    have le := (h.pair i u hu.symm).trans ((card_le_card sub).trans (card_union_le _ _))
    by_cases a : i ∈ row S j
    · rw [ite_eq_left a]
      exact le.trans (Nat.add_le_add_left ((card_le_card inter_subset_right).trans
        (card_singleton j).le) _)
    · rw [ite_eq_right a]
      have em : S i ∩ {j} = ∅ := by
        ext t
        simp only [mem_inter,mem_singleton,notMem_empty,iff_false]
        rintro ⟨t',rfl⟩
        exact a (row_iff.mpr t')
      rwa [em,card_empty] at le
  have cap (i : Point) (hi : i ∈ P) :
      3 ≤ (S i ∩ C).card + (if i ∈ row S r ∩ row S s then 1 else 0) := by
    have ni := (mem_sdiff.mp hi).2
    simp only [mem_insert,mem_singleton,not_or] at ni
    have lr := private_bound x y i r (Ne.symm ni.1) hr
    have ls := private_bound y x i s (Ne.symm ni.2) hs
    rw [inter_comm (S y) (S x)] at ls
    unfold C
    by_cases ir : i ∈ row S r
    · by_cases is : i ∈ row S s
      · simpa only [mem_inter,ir,is,true_and,ite_true] using lr
      · simpa [is] using ls
    · simpa [ir] using lr
  have row_count (t : Row) (ht : t ∈ C) : (row S t ∩ P).card = 6 := by
    obtain ⟨a,b⟩ := mem_inter.mp ht
    have sub : ({x,y} : Finset Point) ⊆ row S t :=
      insert_subset_iff.mpr ⟨row_iff.mpr a,singleton_subset_iff.mpr (row_iff.mpr b)⟩
    have eq : row S t ∩ P = row S t \ {x,y} := by ext; simp [P]
    rw [eq,card_sdiff_of_subset sub,h.balance,card_pair xy]
  have all := sum_le_sum cap
  rw [sum_const,n,Nat.nsmul_eq_mul,sum_add_distrib,
    cross P C S (row S) (fun _ _ => row_iff.symm),sum_congr rfl row_count,
    sum_const,show C.card = 6 from six,Nat.nsmul_eq_mul,← sum_filter,sum_const,
    Nat.nsmul_eq_mul,filter_mem_eq_inter] at all
  have le : (P ∩ (row S r ∩ row S s)).card ≤ 5 :=
    (card_le_card inter_subset_right).trans (h.row_bound rs)
  omega

theorem cap {i j : Point} (ne : S i ≠ S j) : multL S i j ≤ 5 := by
  have a : multL S i j ≤ 7 := (card_le_card inter_subset_left).trans (h.weight i).le
  have b := mt (h.equal_iff i j).mpr ne
  have c := h.no_six i j
  omega

end C1794.Link
