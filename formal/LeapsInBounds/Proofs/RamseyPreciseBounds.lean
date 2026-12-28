module

/- Adapted from calderaprime's RamseyFlagBounds in Leaps in Bounds (MIT).
   The new table carries line coefficients at their full denominator 10^7.
   Separate names keep prior certificates and their evidence unchanged. -/

public import LeapsInBounds.Statements.Ramsey
public import LeapsInBounds.Statements.ThreeColorRamsey
public import LeapsInBounds.Proofs.RamseyPreciseData
public import LeapsInBounds.Proofs.RamseyPreciseTable
import LeapsInBounds.Proofs.RamseyPreciseChecks3
import LeapsInBounds.Proofs.RamseyCounting
import LeapsInBounds.Proofs.RamseyEdgeCounting
import LeapsInBounds.Proofs.Ramsey36

/-!
# Refined Ramsey bounds from four-vertex counts

We use the method, the starting table and the soundness proof of calderaprime.
Compared with that table the edge rows keep the full denominator, and a
linear program recombines degree and codegree constraints with extra
squares. The optimizer and its floating point calculations are outside
the proof. The kernel checks the integer inequality at every allowed
four-vertex coloring, the input lines and each link in the recursion.
The starting theorem is the same R(3,6) ≤ 18 as before.
These are improvements to certified entries in Leaps in Bounds. No
priority over numerical bounds from the literature is intended.
-/

namespace LeapsInBounds.Proofs.RamseyPreciseBounds

open LeapsInBounds.Proofs.RamseyCounting
open LeapsInBounds.Proofs.RamseyCounting.Precise

@[expose] public section

end

lemma seed36 : Bound ![2, 3, 6] 18 :=
  drop2 (ofUpper2 LeapsInBounds.Proofs.Ramsey36.upper)

lemma good1 : ∀ e ∈ env1, e.Good :=
  good_grow seed36 records0 [] (fun _ h => absurd h List.not_mem_nil) check0

lemma good2 : ∀ e ∈ env2, e.Good :=
  good_grow seed36 records1 env1 good1 check1

lemma good3 : ∀ e ∈ env3, e.Good :=
  good_grow seed36 records2 env2 good2 check2

lemma good4 : ∀ e ∈ env4, e.Good :=
  good_grow seed36 records3 env3 good3 check3

lemma good5 : ∀ e ∈ env5, e.Good :=
  good_grow seed36 records4 env4 good4 check4

lemma good6 : ∀ e ∈ env6, e.Good :=
  good_grow seed36 records5 env5 good5 check5

lemma good7 : ∀ e ∈ env7, e.Good :=
  good_grow seed36 records6 env6 good6 check6

lemma good8 : ∀ e ∈ env8, e.Good :=
  good_grow seed36 records7 env7 good7 check7

lemma good9 : ∀ e ∈ env9, e.Good :=
  good_grow seed36 records8 env8 good8 check8

lemma good10 : ∀ e ∈ env10, e.Good :=
  good_grow seed36 records9 env9 good9 check9

lemma good11 : ∀ e ∈ env11, e.Good :=
  good_grow seed36 records10 env10 good10 check10

lemma good12 : ∀ e ∈ env12, e.Good :=
  good_grow seed36 records11 env11 good11 check11

lemma good13 : ∀ e ∈ env13, e.Good :=
  good_grow seed36 records12 env12 good12 check12

lemma good14 : ∀ e ∈ env14, e.Good :=
  good_grow seed36 records13 env13 good13 check13

lemma good15 : ∀ e ∈ env15, e.Good :=
  good_grow seed36 records14 env14 good14 check14

lemma good16 : ∀ e ∈ env16, e.Good :=
  good_grow seed36 records15 env15 good15 check15

lemma good17 : ∀ e ∈ env17, e.Good :=
  good_grow seed36 records16 env16 good16 check16

lemma good18 : ∀ e ∈ env18, e.Good :=
  good_grow seed36 records17 env17 good17 check17

lemma good19 : ∀ e ∈ env19, e.Good :=
  good_grow seed36 records18 env18 good18 check18

lemma good20 : ∀ e ∈ env20, e.Good :=
  good_grow seed36 records19 env19 good19 check19

lemma good21 : ∀ e ∈ env21, e.Good :=
  good_grow seed36 records20 env20 good20 check20

lemma good22 : ∀ e ∈ env22, e.Good :=
  good_grow seed36 records21 env21 good21 check21

lemma good23 : ∀ e ∈ env23, e.Good :=
  good_grow seed36 records22 env22 good22 check22

lemma good24 : ∀ e ∈ env24, e.Good :=
  good_grow seed36 records23 env23 good23 check23

lemma good25 : ∀ e ∈ env25, e.Good :=
  good_grow seed36 records24 env24 good24 check24

lemma good26 : ∀ e ∈ env26, e.Good :=
  good_grow seed36 records25 env25 good25 check25

lemma good27 : ∀ e ∈ env27, e.Good :=
  good_grow seed36 records26 env26 good26 check26

lemma good28 : ∀ e ∈ env28, e.Good :=
  good_grow seed36 records27 env27 good27 check27

lemma good29 : ∀ e ∈ env29, e.Good :=
  good_grow seed36 records28 env28 good28 check28

lemma good30 : ∀ e ∈ env30, e.Good :=
  good_grow seed36 records29 env29 good29 check29

lemma good31 : ∀ e ∈ env31, e.Good :=
  good_grow seed36 records30 env30 good30 check30

lemma good32 : ∀ e ∈ env32, e.Good :=
  good_grow seed36 records31 env31 good31 check31

lemma good33 : ∀ e ∈ env33, e.Good :=
  good_grow seed36 records32 env32 good32 check32

public section

theorem upper_4_4_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 4 9 5466 :=
  toUpper3 (of_has good33
    (show has env33 4 4 9 5466 = true by decide +kernel))

theorem upper_4_4_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 4 10 8350 :=
  toUpper3 (of_has good33
    (show has env33 4 4 10 8350 = true by decide +kernel))

theorem upper_4_5_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 5 9 20305 :=
  toUpper3 (of_has good33
    (show has env33 4 5 9 20305 = true by decide +kernel))

theorem upper_4_5_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 5 10 33288 :=
  toUpper3 (of_has good33
    (show has env33 4 5 10 33288 = true by decide +kernel))

theorem upper_4_6_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 6 9 62139 :=
  toUpper3 (of_has good33
    (show has env33 4 6 9 62139 = true by decide +kernel))

theorem upper_5_5_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 5 9 83940 :=
  toUpper3 (of_has good33
    (show has env33 5 5 9 83940 = true by decide +kernel))

theorem upper_3_7_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 7 10 42621 :=
  toUpper3 (of_has good33
    (show has env33 3 7 10 42621 = true by decide +kernel))

theorem upper_4_6_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 6 10 109253 :=
  toUpper3 (of_has good33
    (show has env33 4 6 10 109253 = true by decide +kernel))

theorem upper_4_7_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 7 9 167463 :=
  toUpper3 (of_has good33
    (show has env33 4 7 9 167463 = true by decide +kernel))

theorem upper_5_5_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 5 10 147403 :=
  toUpper3 (of_has good33
    (show has env33 5 5 10 147403 = true by decide +kernel))

theorem upper_5_6_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 6 9 283121 :=
  toUpper3 (of_has good33
    (show has env33 5 6 9 283121 = true by decide +kernel))

theorem upper_3_8_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 8 10 101344 :=
  toUpper3 (of_has good33
    (show has env33 3 8 10 101344 = true by decide +kernel))

theorem upper_4_7_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 7 10 312111 :=
  toUpper3 (of_has good33
    (show has env33 4 7 10 312111 = true by decide +kernel))

theorem upper_4_8_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 8 9 405488 :=
  toUpper3 (of_has good33
    (show has env33 4 8 9 405488 = true by decide +kernel))

theorem upper_5_6_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 6 10 528489 :=
  toUpper3 (of_has good33
    (show has env33 5 6 10 528489 = true by decide +kernel))

theorem upper_5_7_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 7 9 829520 :=
  toUpper3 (of_has good33
    (show has env33 5 7 9 829520 = true by decide +kernel))

theorem upper_6_6_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 6 9 1040170 :=
  toUpper3 (of_has good33
    (show has env33 6 6 9 1040170 = true by decide +kernel))

theorem upper_3_9_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 9 10 225309 :=
  toUpper3 (of_has good33
    (show has env33 3 9 10 225309 = true by decide +kernel))

theorem upper_4_8_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 8 10 803174 :=
  toUpper3 (of_has good33
    (show has env33 4 8 10 803174 = true by decide +kernel))

theorem upper_4_9_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 9 9 914800 :=
  toUpper3 (of_has good33
    (show has env33 4 9 9 914800 = true by decide +kernel))

theorem upper_5_7_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 7 10 1643865 :=
  toUpper3 (of_has good33
    (show has env33 5 7 10 1643865 = true by decide +kernel))

theorem upper_5_8_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 8 9 2168542 :=
  toUpper3 (of_has good33
    (show has env33 5 8 9 2168542 = true by decide +kernel))

theorem upper_6_6_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 6 10 2065682 :=
  toUpper3 (of_has good33
    (show has env33 6 6 10 2065682 = true by decide +kernel))

theorem upper_6_7_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 7 9 3291007 :=
  toUpper3 (of_has good33
    (show has env33 6 7 9 3291007 = true by decide +kernel))

theorem upper_3_10_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 10 10 466882 :=
  toUpper3 (of_has good33
    (show has env33 3 10 10 466882 = true by decide +kernel))

theorem upper_4_9_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 9 10 1908049 :=
  toUpper3 (of_has good33
    (show has env33 4 9 10 1908049 = true by decide +kernel))

theorem upper_5_8_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 8 10 4541788 :=
  toUpper3 (of_has good33
    (show has env33 5 8 10 4541788 = true by decide +kernel))

theorem upper_5_9_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 9 9 5199801 :=
  toUpper3 (of_has good33
    (show has env33 5 9 9 5199801 = true by decide +kernel))

theorem upper_6_7_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 7 10 6902088 :=
  toUpper3 (of_has good33
    (show has env33 6 7 10 6902088 = true by decide +kernel))

theorem upper_6_8_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 8 9 9203350 :=
  toUpper3 (of_has good33
    (show has env33 6 8 9 9203350 = true by decide +kernel))

theorem upper_7_7_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 7 7 9 11122451 :=
  toUpper3 (of_has good33
    (show has env33 7 7 9 11122451 = true by decide +kernel))

theorem upper_8_14 : LeapsInBounds.Ramsey.UpperBound 8 14 41035 :=
  toUpper2 (Bound.drop (of_has good33
    (show has env33 2 8 14 41035 = true by decide +kernel)))

theorem upper_4_10_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 10 10 4214551 :=
  toUpper3 (of_has good33
    (show has env33 4 10 10 4214551 = true by decide +kernel))

theorem upper_5_9_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 9 10 11531591 :=
  toUpper3 (of_has good33
    (show has env33 5 9 10 11531591 = true by decide +kernel))

theorem upper_6_8_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 8 10 20481788 :=
  toUpper3 (of_has good33
    (show has env33 6 8 10 20481788 = true by decide +kernel))

theorem upper_6_9_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 9 9 23461502 :=
  toUpper3 (of_has good33
    (show has env33 6 9 9 23461502 = true by decide +kernel))

theorem upper_7_7_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 7 7 10 24719969 :=
  toUpper3 (of_has good33
    (show has env33 7 7 10 24719969 = true by decide +kernel))

theorem upper_7_8_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 7 8 9 33172531 :=
  toUpper3 (of_has good33
    (show has env33 7 8 9 33172531 = true by decide +kernel))

theorem upper_8_15 : LeapsInBounds.Ramsey.UpperBound 8 15 59272 :=
  toUpper2 (Bound.drop (of_has good33
    (show has env33 2 8 15 59272 = true by decide +kernel)))

theorem upper_9_14 : LeapsInBounds.Ramsey.UpperBound 9 14 107154 :=
  toUpper2 (Bound.drop (of_has good33
    (show has env33 2 9 14 107154 = true by decide +kernel)))

theorem upper_10_13 : LeapsInBounds.Ramsey.UpperBound 10 13 157540 :=
  toUpper2 (Bound.drop (of_has good33
    (show has env33 2 10 13 157540 = true by decide +kernel)))

theorem upper_5_10_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 10 10 26928740 :=
  toUpper3 (of_has good33
    (show has env33 5 10 10 26928740 = true by decide +kernel))

theorem upper_6_9_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 9 10 54981828 :=
  toUpper3 (of_has good33
    (show has env33 6 9 10 54981828 = true by decide +kernel))

theorem upper_7_8_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 7 8 10 77747179 :=
  toUpper3 (of_has good33
    (show has env33 7 8 10 77747179 = true by decide +kernel))

theorem upper_7_9_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 7 9 9 89318059 :=
  toUpper3 (of_has good33
    (show has env33 7 9 9 89318059 = true by decide +kernel))

theorem upper_8_8_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 8 8 9 104769596 :=
  toUpper3 (of_has good33
    (show has env33 8 8 9 104769596 = true by decide +kernel))

theorem upper_9_15 : LeapsInBounds.Ramsey.UpperBound 9 15 162308 :=
  toUpper2 (Bound.drop (of_has good33
    (show has env33 2 9 15 162308 = true by decide +kernel)))

theorem upper_10_14 : LeapsInBounds.Ramsey.UpperBound 10 14 258919 :=
  toUpper2 (Bound.drop (of_has good33
    (show has env33 2 10 14 258919 = true by decide +kernel)))

theorem upper_6_10_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 10 10 135850813 :=
  toUpper3 (of_has good33
    (show has env33 6 10 10 135850813 = true by decide +kernel))

theorem upper_7_9_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 7 9 10 220974513 :=
  toUpper3 (of_has good33
    (show has env33 7 9 10 220974513 = true by decide +kernel))

theorem upper_8_8_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 8 8 10 259104505 :=
  toUpper3 (of_has good33
    (show has env33 8 8 10 259104505 = true by decide +kernel))

theorem upper_8_9_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 8 9 9 298220136 :=
  toUpper3 (of_has good33
    (show has env33 8 9 9 298220136 = true by decide +kernel))

theorem upper_10_15 : LeapsInBounds.Ramsey.UpperBound 10 15 412042 :=
  toUpper2 (Bound.drop (of_has good33
    (show has env33 2 10 15 412042 = true by decide +kernel)))

theorem upper_7_10_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 7 10 10 573762979 :=
  toUpper3 (of_has good33
    (show has env33 7 10 10 573762979 = true by decide +kernel))

theorem upper_8_9_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 8 9 10 775035106 :=
  toUpper3 (of_has good33
    (show has env33 8 9 10 775035106 = true by decide +kernel))

theorem upper_9_9_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 9 9 9 891744975 :=
  toUpper3 (of_has good33
    (show has env33 9 9 9 891744975 = true by decide +kernel))

theorem upper_8_10_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 8 10 10 2116118626 :=
  toUpper3 (of_has good33
    (show has env33 8 10 10 2116118626 = true by decide +kernel))

theorem upper_9_9_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 9 9 10 2436434642 :=
  toUpper3 (of_has good33
    (show has env33 9 9 10 2436434642 = true by decide +kernel))

theorem upper_9_10_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 9 10 10 6971789365 :=
  toUpper3 (of_has good33
    (show has env33 9 10 10 6971789365 = true by decide +kernel))

theorem upper_10_10_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 10 10 10 20877428744 :=
  toUpper3 (of_has good33
    (show has env33 10 10 10 20877428744 = true by decide +kernel))

end

end LeapsInBounds.Proofs.RamseyPreciseBounds
