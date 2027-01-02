import LeapsInBounds.Proofs.SparseTriangle

/- Short integer instances of the edge count from Graver and Yackel.
   Each goal below is a lower bound on the degree sum in a triangle-free graph. -/
namespace LeapsInBounds.Proofs.SparseTriangle
open LeapsInBounds.Proofs.RamseyCounting
set_option maxHeartbeats 1400000

theorem r32 : Bound ![3,2] 3 := by
  intro V _ c sy S sn
  obtain ⟨T,ts,t3⟩ := Finset.exists_subset_card_eq sn
  by_cases h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x y = 0
  · exact ⟨0,T,ts,t3,h⟩
  push Not at h
  obtain ⟨x,hx,y,hy,xy,col⟩ := h
  have hs : ({x,y} : Finset V) ⊆ S :=
    Finset.insert_subset (ts hx) (Finset.singleton_subset_iff.mpr (ts hy))
  refine ⟨1,{x,y},hs,?_,?_⟩
  · rw [Finset.card_insert_of_notMem (by simpa using xy),Finset.card_singleton]
    rfl
  · have p := fin2_eq_one _ col
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro a (rfl|rfl) b (rfl|rfl) e
    · exact (e rfl).elim
    · exact p
    · exact (sy _ _).trans p
    · exact (e rfl).elim

section
variable (r33 : Bound ![3,3] 6) (r34 : Bound ![3,4] 9)
    (r35 : Bound ![3,5] 14) (r36 : Bound ![3,6] 18)
include r33 r34 r35 r36

omit r34 r35 r36 in
theorem need_4_8 : Need 4 8 20 := by
  refine line (r33) 3 12 ?_ (by decide) (by decide)
  intro d lo hi
  interval_cases d
  · exact ⟨10, basic r32 (by decide), by decide⟩
  · exact ⟨4, basic r32 (by decide), by decide⟩

omit r34 r35 r36 in
theorem need_4_7 : Need 4 7 12 := by
  refine line (r33) (-1) 13 ?_ (by decide) (by decide)
  intro d lo hi
  interval_cases d
  · exact ⟨10, basic r32 (by decide), by decide⟩
  · exact ⟨4, basic r32 (by decide), by decide⟩
  · exact ⟨0, trivial_need _ _, by decide⟩

omit r35 r36 in
theorem need_5_12 : Need 5 12 40 := by
  refine line (r34) 5 23 ?_ (by decide) (by decide)
  intro d lo hi
  interval_cases d
  · exact ⟨20, need_4_8 r33, by decide⟩
  · exact ⟨12, need_4_7 r33, by decide⟩

omit r35 r36 in
theorem need_5_11 : Need 5 11 30 := by
  refine line (r34) 2 24 ?_ (by decide) (by decide)
  intro d lo hi
  interval_cases d
  · exact ⟨20, need_4_8 r33, by decide⟩
  · exact ⟨12, need_4_7 r33, by decide⟩
  · exact ⟨0, trivial_need _ _, by decide⟩

omit r36 in
theorem need_6_17 : Need 6 17 76 := by
  refine line (r35) 8 40 ?_ (by decide) (by decide)
  intro d lo hi
  interval_cases d
  · exact ⟨52, basic r34 (by decide), by decide⟩
  · exact ⟨40, need_5_12 r33 r34, by decide⟩
  · exact ⟨30, need_5_11 r33 r34, by decide⟩

theorem need_7_24 : Need 7 24 240 := by
  refine line (r36) 23 10 ?_ (by decide) (by decide)
  intro d lo hi
  interval_cases d
  · exact ⟨76, need_6_17 r33 r34 r35, by decide⟩

theorem r37 : Bound ![3,7] 24 := finish (need_7_24 r33 r34 r35 r36) (by decide)

omit r35 r36 in
theorem need_5_10 : Need 5 10 20 := by
  refine line (r34) (-3) 25 ?_ (by decide) (by decide)
  intro d lo hi
  interval_cases d
  · exact ⟨20, need_4_8 r33, by decide⟩
  · exact ⟨12, need_4_7 r33, by decide⟩
  · exact ⟨0, trivial_need _ _, by decide⟩
  · exact ⟨0, trivial_need _ _, by decide⟩

omit r36 in
theorem need_6_16 : Need 6 16 62 := by
  refine line (r35) 4 46 ?_ (by decide) (by decide)
  intro d lo hi
  interval_cases d
  · exact ⟨52, basic r34 (by decide), by decide⟩
  · exact ⟨40, need_5_12 r33 r34, by decide⟩
  · exact ⟨30, need_5_11 r33 r34, by decide⟩
  · exact ⟨20, need_5_10 r33 r34, by decide⟩

omit r34 r35 r36 in
theorem need_4_6 : Need 4 6 6 := by
  refine line (r33) (-5) 10 ?_ (by decide) (by decide)
  intro d lo hi
  interval_cases d
  · exact ⟨10, basic r32 (by decide), by decide⟩
  · exact ⟨4, basic r32 (by decide), by decide⟩
  · exact ⟨0, trivial_need _ _, by decide⟩
  · exact ⟨0, trivial_need _ _, by decide⟩

omit r35 r36 in
theorem need_5_9 : Need 5 9 14 := by
  refine line (r34) (-2) 16 ?_ (by decide) (by decide)
  intro d lo hi
  interval_cases d
  · exact ⟨16, basic r33 (by decide), by decide⟩
  · exact ⟨12, need_4_7 r33, by decide⟩
  · exact ⟨6, need_4_6 r33, by decide⟩
  · exact ⟨0, trivial_need _ _, by decide⟩
  · exact ⟨0, trivial_need _ _, by decide⟩

omit r36 in
theorem need_6_15 : Need 6 15 50 := by
  refine line (r35) 4 36 ?_ (by decide) (by decide)
  intro d lo hi
  interval_cases d
  · exact ⟨52, basic r34 (by decide), by decide⟩
  · exact ⟨36, basic r34 (by decide), by decide⟩
  · exact ⟨30, need_5_11 r33 r34, by decide⟩
  · exact ⟨20, need_5_10 r33 r34, by decide⟩
  · exact ⟨14, need_5_9 r33 r34, by decide⟩

theorem need_7_22 : Need 7 22 114 := by
  refine line (r36) 8 72 ?_ (by decide) (by decide)
  intro d lo hi
  interval_cases d
  · exact ⟨76, need_6_17 r33 r34 r35, by decide⟩
  · exact ⟨62, need_6_16 r33 r34 r35, by decide⟩
  · exact ⟨50, need_6_15 r33 r34 r35, by decide⟩

theorem need_8_30 : Need 8 30 270 := by
  refine line (r37 r33 r34 r35 r36) 29 9 ?_ (by decide) (by decide)
  intro d lo hi
  interval_cases d
  · exact ⟨115, basic r36 (by decide), by decide⟩
  · exact ⟨114, need_7_22 r33 r34 r35 r36, by decide⟩

theorem r38 : Bound ![3,8] 30 := finish (need_8_30 r33 r34 r35 r36) (by decide)

end
end LeapsInBounds.Proofs.SparseTriangle
