import LeapsInBounds.Proofs.Geo.CatalogShape
import Mathlib.Data.Fintype.EquivFin

namespace C1584.StarTable
open Finset
set_option maxHeartbeats 2500000

theorem extendRow {r : Nat} {R : Finset (Fin 13)} (h : points r ⊆ R)
    (s : R.card = 7) (w : size13 r = 6 ∨ size13 r = 7) :
    ∃ v ∈ expand r, R ⊆ points v := by
  rcases w with w|w
  · have a : (R \ points r).card = 1 := by rw [card_sdiff_of_subset h,s,size_points,w]
    obtain ⟨j,hj⟩ := card_eq_one.mp a
    have m := (mem_sdiff.mp (show j ∈ R \ points r by simp [hj])).2
    have no : r.testBit j.val ≠ true := fun e => m (mem_filter.mpr ⟨mem_univ _,e⟩)
    refine ⟨r ||| 2^j.val,?_,?_⟩
    · unfold expand
      unfold size13 at w; rw [w,ite_eq_left (by decide : (6 == (6:Nat)) = true)]
      exact List.mem_map.mpr ⟨j.val,List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt,
        by simpa using no⟩,rfl⟩
    · intro i hi
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow]
      by_cases hit : r.testBit i.val = true
      · exact Or.inl hit
      have : i ∈ R \ points r := mem_sdiff.mpr ⟨hi,fun a => hit (mem_filter.mp a).2⟩
      rw [hj,mem_singleton] at this
      simp [this]
  · refine ⟨r,?_,(eq_of_subset_of_card_le h (by rw [size_points,s,w])).symm.subset⟩
    unfold expand
    unfold size13 at w; rw [w]
    simp

end C1584.StarTable
