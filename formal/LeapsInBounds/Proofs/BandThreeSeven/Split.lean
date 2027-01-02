module
public import LeapsInBounds.Proofs.BandThreeSeven.Symmetry
public import LeapsInBounds.Proofs.MapFoldingTranspose
public import LeapsInBounds.Proofs.BandThreeSeven.Calc

@[expose] public section
namespace LeapsInBounds.Proofs.BandThreeSeven
open LeapsInBounds.Folding MapFoldingEnumeration Strip64Packed Strip64Intervals BandMasks64
set_option maxHeartbeats 2000000


set_option maxRecDepth 50000

theorem first_two (ts : List (List Rule)) :
    countInsertions ([] :: [] :: ts) [0] = 2 * countInsertions ts [0,2,1] := by
  have a : extensions [] [0] = [[0,1]] := rfl
  have b : extensions [] [0,1] = [[0,2,1],[0,1,2]] := rfl
  have q := count_mirror ts [0,2,1] (by simp)
  change countInsertions ts [0,1,2] = _ at q
  rw [countInsertions,a,List.map_singleton,List.sum_singleton,countInsertions,b]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,q,two_mul]


def quarter : List (List Rule) := (schedule (rules 7 3) 1 20).drop 2
def hd := (tab.take 11).drop 2
def pre := frontier hd 3 4224 262144

private theorem toGaps (ss : List (List Rule)) (hs : ss.length = 18) :
    countInsertions ss [0,2,1] = countGaps (ss.map (·.map packRule)) 3 4224 262144 := by
  have q := countGaps_cardinality ss [0,2,1] (by rw [hs];decide) (by simp)
  rw [length_insertions] at q
  exact q.symm

private theorem separate (answer : ℕ) (tests q u v : List (List Rule))
    (e : answer = (7*3) * countInsertions tests [0])
    (sq : tests = [] :: [] :: q) (hq : q.length = 18)
    (cut : q.map (·.map packRule) = u ++ v) :
    answer = 42 * countGaps (u ++ v) 3 4224 262144 := by
  rw [e,sq,first_two,toGaps q hq,cut,← Nat.mul_assoc]

private theorem splitTail (u v : List (List Rule)) (hu : u.length=9) :
    countGaps (u ++ v) 3 4224 262144 =
    ((frontier u 3 4224 262144).map fun x => quick v 12 x 4722366482869645213696).sum := by
  rw [countGaps_split,hu]
  simp only [quick_eq,maskedCount_eq]
  rfl

set_option maxHeartbeats 400000 in
theorem as_sum : count 3 7 = 42 * (pre.map calcOne).sum :=
  (separate (count 3 7) (schedule (rules 7 3) 1 (7*3-1)) quarter hd tl
    ((MapFoldingTranspose.count_transpose 3 7).trans (count_by_insertion 7 3 (by decide)))
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).trans
    (congrArg (42*·) (splitTail hd tl (by decide +kernel)))

end LeapsInBounds.Proofs.BandThreeSeven
