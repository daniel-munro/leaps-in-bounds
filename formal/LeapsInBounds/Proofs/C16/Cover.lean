module

public import LeapsInBounds.Proofs.C16.Counting
public import LeapsInBounds.Proofs.C16.Motion
public import LeapsInBounds.Proofs.C16.Case0
public import LeapsInBounds.Proofs.C16.Case1
public import LeapsInBounds.Proofs.C16.Case2
public import LeapsInBounds.Proofs.C16.Case3
public import LeapsInBounds.Proofs.C16.Case4
public import LeapsInBounds.Proofs.C16.Case5
public import LeapsInBounds.Proofs.C16.Case6
public import LeapsInBounds.Proofs.C16.Case7

namespace LeapsInBounds.Proofs.C16

private theorem prepend {a : List ℕ} {l : List (List ℕ)} (h : Banned a)
    (hs : ∀ r ∈ l, Banned r) : ∀ r ∈ a :: l, Banned r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact h
  · exact hs r hr

private theorem combine {a b : List (List ℕ)} (ha : ∀ r ∈ a, Banned r)
    (hb : ∀ r ∈ b, Banned r) : ∀ r ∈ a ++ b, Banned r := by
  intro r hr
  exact (List.mem_append.mp hr).elim (ha r) (hb r)

private theorem transported (xs ys : List ℕ) (fx fy : Bool) (k : ℤ)
    (h : Banned xs) (hc : MoveOK xs fx fy k)
    (he : xs.map (move fx fy k) = ys) : Banned ys := by
  rw [← he]
  exact move_banned xs fx fy k h hc

private def batch0 : List (List ℕ) :=
  [[0,4,5,8,9,12],
   [4,8,9,12,13,16],
   [3,7,6,11,10,15],
   [7,11,10,15,14,19],
   [1,2,3,4,5,6,7,9],
   [9,10,11,12,13,14,15,17],
   [9,10,11,4,5,6,7,1],
   [10,9,8,15,14,13,12,18],
   [10,9,8,7,6,5,4,2],
   [0,1,4,5,8,12,16],
   [16,17,12,13,8,4,0],
   [3,2,7,6,11,15,19]]

set_option maxHeartbeats 1500000 in
private theorem ban0 : ∀ r ∈ batch0, Banned r := by
  unfold batch0
  refine prepend ?_ ?_
  · exact pattern0
  refine prepend ?_ ?_
  · exact transported [0,4,5,8,9,12] _ false false (1)
      pattern0 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,4,5,8,9,12] _ true false (0)
      pattern0 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,4,5,8,9,12] _ true false (1)
      pattern0 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern1
  refine prepend ?_ ?_
  · exact transported [1,2,3,4,5,6,7,9] _ false false (2)
      pattern1 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [1,2,3,4,5,6,7,9] _ false true (-2)
      pattern1 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [1,2,3,4,5,6,7,9] _ true false (2)
      pattern1 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [1,2,3,4,5,6,7,9] _ true true (-2)
      pattern1 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern2
  refine prepend ?_ ?_
  · exact transported [0,1,4,5,8,12,16] _ false true (0)
      pattern2 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,4,5,8,12,16] _ true false (0)
      pattern2 (by decide) (by decide)
  simp

private def batch1 : List (List ℕ) :=
  [[19,18,15,14,11,7,3],
   [0,1,4,5,8,9,13],
   [16,17,12,13,8,9,5],
   [3,2,7,6,11,10,14],
   [19,18,15,14,11,10,6],
   [0,1,2,4,5,6,9,10],
   [16,17,18,12,13,14,9,10],
   [3,2,1,7,6,5,10,9],
   [7,6,5,11,10,9,14,13],
   [19,18,17,15,14,13,10,9],
   [15,14,13,11,10,9,6,5],
   [0,1,4,5,9,12,13,16,17]]

set_option maxHeartbeats 1500000 in
private theorem ban1 : ∀ r ∈ batch1, Banned r := by
  unfold batch1
  refine prepend ?_ ?_
  · exact transported [0,1,4,5,8,12,16] _ true true (0)
      pattern2 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern3
  refine prepend ?_ ?_
  · exact transported [0,1,4,5,8,9,13] _ false true (0)
      pattern3 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,4,5,8,9,13] _ true false (0)
      pattern3 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,4,5,8,9,13] _ true true (0)
      pattern3 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern4
  refine prepend ?_ ?_
  · exact transported [0,1,2,4,5,6,9,10] _ false true (0)
      pattern4 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,4,5,6,9,10] _ true false (0)
      pattern4 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,4,5,6,9,10] _ true false (1)
      pattern4 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,4,5,6,9,10] _ true true (0)
      pattern4 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,4,5,6,9,10] _ true true (-1)
      pattern4 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern5
  simp

private def batch2 : List (List ℕ) :=
  [[3,2,7,6,10,15,14,19,18],
   [0,1,2,4,5,6,8,12],
   [0,1,2,3,5,6,8,9,12,13],
   [4,5,6,7,9,10,12,13,16,17],
   [12,13,14,15,9,10,4,5,0,1],
   [7,6,5,4,10,9,15,14,19,18],
   [15,14,13,12,10,9,7,6,3,2],
   [0,1,4,5,6,7,8,12],
   [4,5,8,9,10,11,12,16],
   [16,17,12,13,14,15,8,4],
   [12,13,8,9,10,11,4,0],
   [3,2,7,6,5,4,11,15]]

set_option maxHeartbeats 1500000 in
private theorem ban2 : ∀ r ∈ batch2, Banned r := by
  unfold batch2
  refine prepend ?_ ?_
  · exact transported [0,1,4,5,9,12,13,16,17] _ true false (0)
      pattern5 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern6
  refine prepend ?_ ?_
  · exact pattern7
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,5,6,8,9,12,13] _ false false (1)
      pattern7 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,5,6,8,9,12,13] _ false true (-1)
      pattern7 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,5,6,8,9,12,13] _ true false (1)
      pattern7 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,5,6,8,9,12,13] _ true true (-1)
      pattern7 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern8
  refine prepend ?_ ?_
  · exact transported [0,1,4,5,6,7,8,12] _ false false (1)
      pattern8 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,4,5,6,7,8,12] _ false true (0)
      pattern8 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,4,5,6,7,8,12] _ false true (-1)
      pattern8 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,4,5,6,7,8,12] _ true false (0)
      pattern8 (by decide) (by decide)
  simp

private def batch3 : List (List ℕ) :=
  [[7,6,11,10,9,8,15,19],
   [19,18,15,14,13,12,11,7],
   [15,14,11,10,9,8,7,3],
   [0,1,2,3,4,6,7,8,12,16],
   [16,17,18,19,12,14,15,8,4,0],
   [3,2,1,0,7,5,4,11,15,19],
   [19,18,17,16,15,13,12,11,7,3],
   [0,1,2,3,5,6,8,10,12,13,16,17],
   [16,17,18,19,13,14,8,10,4,5,0,1],
   [3,2,1,0,6,5,11,9,15,14,19,18],
   [19,18,17,16,14,13,11,9,7,6,3,2],
   [0,1,2,3,5,6,9,10,13]]

set_option maxHeartbeats 1500000 in
private theorem ban3 : ∀ r ∈ batch3, Banned r := by
  unfold batch3
  refine prepend ?_ ?_
  · exact transported [0,1,4,5,6,7,8,12] _ true false (1)
      pattern8 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,4,5,6,7,8,12] _ true true (0)
      pattern8 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,4,5,6,7,8,12] _ true true (-1)
      pattern8 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern9
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,4,6,7,8,12,16] _ false true (0)
      pattern9 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,4,6,7,8,12,16] _ true false (0)
      pattern9 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,4,6,7,8,12,16] _ true true (0)
      pattern9 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern10
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,5,6,8,10,12,13,16,17] _ false true (0)
      pattern10 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,5,6,8,10,12,13,16,17] _ true false (0)
      pattern10 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,5,6,8,10,12,13,16,17] _ true true (0)
      pattern10 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern11
  simp

private def batch4 : List (List ℕ) :=
  [[16,17,18,19,13,14,9,10,5],
   [3,2,1,0,6,5,10,9,14],
   [19,18,17,16,14,13,10,9,6],
   [0,1,2,3,4,6,7,8,9,12,13],
   [16,17,18,19,12,14,15,8,9,4,5],
   [3,2,1,0,7,5,4,11,10,15,14],
   [19,18,17,16,15,13,12,11,10,7,6],
   [0,4,6,8,9,10,11,12,14,16],
   [3,7,5,11,10,9,8,15,13,19],
   [0,1,2,6,8,9,10,12,13,16,17],
   [16,17,18,14,8,9,10,4,5,0,1],
   [3,2,1,5,11,10,9,15,14,19,18]]

set_option maxHeartbeats 1500000 in
private theorem ban4 : ∀ r ∈ batch4, Banned r := by
  unfold batch4
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,5,6,9,10,13] _ false true (0)
      pattern11 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,5,6,9,10,13] _ true false (0)
      pattern11 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,5,6,9,10,13] _ true true (0)
      pattern11 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern12
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,4,6,7,8,9,12,13] _ false true (0)
      pattern12 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,4,6,7,8,9,12,13] _ true false (0)
      pattern12 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,4,6,7,8,9,12,13] _ true true (0)
      pattern12 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern13
  refine prepend ?_ ?_
  · exact transported [0,4,6,8,9,10,11,12,14,16] _ true false (0)
      pattern13 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern14
  refine prepend ?_ ?_
  · exact transported [0,1,2,6,8,9,10,12,13,16,17] _ false true (0)
      pattern14 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,6,8,9,10,12,13,16,17] _ true false (0)
      pattern14 (by decide) (by decide)
  simp

private def batch5 : List (List ℕ) :=
  [[19,18,17,13,11,10,9,7,6,3,2],
   [0,1,2,3,4,5,6,7,8],
   [16,17,18,19,12,13,14,15,8],
   [3,2,1,0,7,6,5,4,11],
   [19,18,17,16,15,14,13,12,11],
   [1,2,3,4,5,6,7,10,12,13],
   [5,6,7,8,9,10,11,14,16,17],
   [17,18,19,12,13,14,15,10,4,5],
   [13,14,15,8,9,10,11,6,0,1],
   [2,1,0,7,6,5,4,9,15,14],
   [6,5,4,11,10,9,8,13,19,18],
   [18,17,16,15,14,13,12,9,7,6]]

set_option maxHeartbeats 1500000 in
private theorem ban5 : ∀ r ∈ batch5, Banned r := by
  unfold batch5
  refine prepend ?_ ?_
  · exact transported [0,1,2,6,8,9,10,12,13,16,17] _ true true (0)
      pattern14 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern15
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,4,5,6,7,8] _ false true (0)
      pattern15 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,4,5,6,7,8] _ true false (0)
      pattern15 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,4,5,6,7,8] _ true true (0)
      pattern15 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern16
  refine prepend ?_ ?_
  · exact transported [1,2,3,4,5,6,7,10,12,13] _ false false (1)
      pattern16 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [1,2,3,4,5,6,7,10,12,13] _ false true (0)
      pattern16 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [1,2,3,4,5,6,7,10,12,13] _ false true (-1)
      pattern16 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [1,2,3,4,5,6,7,10,12,13] _ true false (0)
      pattern16 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [1,2,3,4,5,6,7,10,12,13] _ true false (1)
      pattern16 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [1,2,3,4,5,6,7,10,12,13] _ true true (0)
      pattern16 (by decide) (by decide)
  simp

private def batch6 : List (List ℕ) :=
  [[14,13,12,11,10,9,8,5,3,2],
   [0,1,2,4,5,6,10,12,13,16,17],
   [16,17,18,12,13,14,10,4,5,0,1],
   [3,2,1,7,6,5,9,15,14,19,18],
   [19,18,17,15,14,13,9,7,6,3,2],
   [0,1,2,4,5,6,8,10,13],
   [16,17,18,12,13,14,8,10,5],
   [3,2,1,7,6,5,11,9,14],
   [19,18,17,15,14,13,11,9,6],
   [0,4,7,8,9,10,11,12,15,16],
   [1,2,3,4,7,8,9,10,12,13,14],
   [6,5,4,11,8,15,14,13,19,18,17]]

set_option maxHeartbeats 1500000 in
private theorem ban6 : ∀ r ∈ batch6, Banned r := by
  unfold batch6
  refine prepend ?_ ?_
  · exact transported [1,2,3,4,5,6,7,10,12,13] _ true true (-1)
      pattern16 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern17
  refine prepend ?_ ?_
  · exact transported [0,1,2,4,5,6,10,12,13,16,17] _ false true (0)
      pattern17 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,4,5,6,10,12,13,16,17] _ true false (0)
      pattern17 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,4,5,6,10,12,13,16,17] _ true true (0)
      pattern17 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern18
  refine prepend ?_ ?_
  · exact transported [0,1,2,4,5,6,8,10,13] _ false true (0)
      pattern18 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,4,5,6,8,10,13] _ true false (0)
      pattern18 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,4,5,6,8,10,13] _ true true (0)
      pattern18 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern19
  refine prepend ?_ ?_
  · exact pattern20
  refine prepend ?_ ?_
  · exact transported [1,2,3,4,7,8,9,10,12,13,14] _ true false (1)
      pattern20 (by decide) (by decide)
  simp

private def batch7 : List (List ℕ) :=
  [[14,13,12,11,8,7,6,5,3,2,1],
   [0,1,2,3,5,6,8,9,10,11,12,15],
   [16,17,18,19,13,14,8,9,10,11,4,7],
   [0,1,2,3,4,5,6,7,12,13,14,15,16,17,18,19],
   [0,1,2,3,4,6,7,9,10,12,13,15,16,17,18,19],
   [16,17,18,19,12,14,15,9,10,4,5,7,0,1,2,3],
   [0,1,2,3,5,7,8,9,10,12,14,15,16,17,18,19],
   [16,17,18,19,13,15,8,9,10,4,6,7,0,1,2,3],
   [3,2,1,0,6,4,11,10,9,15,13,12,19,18,17,16],
   [19,18,17,16,14,12,11,10,9,7,5,4,3,2,1,0],
   [1,2,3,4,5,6,8,10,11,12,13,15,16,17,18,19],
   [17,18,19,12,13,14,8,10,11,4,5,7,0,1,2,3]]

set_option maxHeartbeats 1500000 in
private theorem ban7 : ∀ r ∈ batch7, Banned r := by
  unfold batch7
  refine prepend ?_ ?_
  · exact transported [1,2,3,4,7,8,9,10,12,13,14] _ true true (-1)
      pattern20 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern21
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,5,6,8,9,10,11,12,15] _ false true (0)
      pattern21 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern22
  refine prepend ?_ ?_
  · exact pattern23
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,4,6,7,9,10,12,13,15,16,17,18,19] _ false true (0)
      pattern23 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern24
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,5,7,8,9,10,12,14,15,16,17,18,19] _ false true (0)
      pattern24 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,5,7,8,9,10,12,14,15,16,17,18,19] _ true false (0)
      pattern24 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,5,7,8,9,10,12,14,15,16,17,18,19] _ true true (0)
      pattern24 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern25
  refine prepend ?_ ?_
  · exact transported [1,2,3,4,5,6,8,10,11,12,13,15,16,17,18,19] _ false true (0)
      pattern25 (by decide) (by decide)
  simp

private def batch8 : List (List ℕ) :=
  [[2,1,0,7,6,5,11,9,8,15,14,12,19,18,17,16],
   [18,17,16,15,14,13,11,9,8,7,6,4,3,2,1,0],
   [0,2,3,4,5,6,9,10,11,12,13,15,16,17,18,19],
   [16,18,19,12,13,14,9,10,11,4,5,7,0,1,2,3],
   [3,1,0,7,6,5,10,9,8,15,14,12,19,18,17,16],
   [19,17,16,15,14,13,10,9,8,7,6,4,3,2,1,0],
   [1,2,3,4,5,6,9,10,11,12,13,15,16,17,18,19],
   [17,18,19,12,13,14,9,10,11,4,5,7,0,1,2,3],
   [2,1,0,7,6,5,10,9,8,15,14,12,19,18,17,16],
   [18,17,16,15,14,13,10,9,8,7,6,4,3,2,1,0],
   [0,1,2,3,5,7,8,9,10,11,12,14,16,17,18,19],
   [16,17,18,19,13,15,8,9,10,11,4,6,0,1,2,3]]

set_option maxHeartbeats 1500000 in
private theorem ban8 : ∀ r ∈ batch8, Banned r := by
  unfold batch8
  refine prepend ?_ ?_
  · exact transported [1,2,3,4,5,6,8,10,11,12,13,15,16,17,18,19] _ true false (0)
      pattern25 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [1,2,3,4,5,6,8,10,11,12,13,15,16,17,18,19] _ true true (0)
      pattern25 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern26
  refine prepend ?_ ?_
  · exact transported [0,2,3,4,5,6,9,10,11,12,13,15,16,17,18,19] _ false true (0)
      pattern26 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,2,3,4,5,6,9,10,11,12,13,15,16,17,18,19] _ true false (0)
      pattern26 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,2,3,4,5,6,9,10,11,12,13,15,16,17,18,19] _ true true (0)
      pattern26 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern27
  refine prepend ?_ ?_
  · exact transported [1,2,3,4,5,6,9,10,11,12,13,15,16,17,18,19] _ false true (0)
      pattern27 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [1,2,3,4,5,6,9,10,11,12,13,15,16,17,18,19] _ true false (0)
      pattern27 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [1,2,3,4,5,6,9,10,11,12,13,15,16,17,18,19] _ true true (0)
      pattern27 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact pattern28
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,5,7,8,9,10,11,12,14,16,17,18,19] _ false true (0)
      pattern28 (by decide) (by decide)
  simp

private def batch9 : List (List ℕ) :=
  [[0,1,2,3,5,7,8,9,10,11,12,15,16,17,18,19],
   [16,17,18,19,13,15,8,9,10,11,4,7,0,1,2,3],
   [3,2,1,0,6,4,11,10,9,8,15,12,19,18,17,16],
   [19,18,17,16,14,12,11,10,9,8,7,4,3,2,1,0]]

set_option maxHeartbeats 1500000 in
private theorem ban9 : ∀ r ∈ batch9, Banned r := by
  unfold batch9
  refine prepend ?_ ?_
  · exact pattern29
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,5,7,8,9,10,11,12,15,16,17,18,19] _ false true (0)
      pattern29 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,5,7,8,9,10,11,12,15,16,17,18,19] _ true false (0)
      pattern29 (by decide) (by decide)
  refine prepend ?_ ?_
  · exact transported [0,1,2,3,5,7,8,9,10,11,12,15,16,17,18,19] _ true true (0)
      pattern29 (by decide) (by decide)
  simp

private def obstructions : List (List ℕ) :=
  batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9

private theorem banned : ∀ r ∈ obstructions, Banned r := by
  unfold obstructions
  exact (combine (combine (combine (combine (combine (combine (combine (combine (combine ban0 ban1) ban2) ban3) ban4) ban5) ban6) ban7) ban8) ban9)

set_option maxRecDepth 4096 in
private theorem bounds : ∀ r ∈ obstructions, ∀ i ∈ r, i < 20 := by
  decide +kernel

private def masks : List (ℕ × ℕ) :=
  [(0,5090522900221147783408572553726),
   (1,317003705792692790814643183023),
   (2,1267741594867383725873096390383),
   (3,20361728921955917366764978530283),
   (4,427278778644340688274530462718124),
   (5,4748785427817193200784359343627438),
   (6,3661660218221693212796092865083051),
   (7,1465745815368685728442487375619747),
   (8,16178485589140823284037630007420),
   (9,59605360510743071823793069580),
   (10,237870173978973013543707770387),
   (11,64654983063156690886623778203539),
   (12,854557525881587433202267220326748),
   (13,4321511926517317740554921574112093),
   (14,2439304252920313256697310820855639),
   (15,2688102718027471793312758207801171),
   (16,10180893503459608636530634766845),
   (17,633891382303464083446826777567),
   (18,2535367253204372271969670459263),
   (19,40723341908562103239142922971127)]

set_option maxRecDepth 4096 in
private theorem computed :
    (List.range 20).map (fun i => (i, avoidMask i obstructions)) = masks := by
  decide +kernel

/- Choose the four empty cells in all possible ways. In each case
a forbidden pattern remains entirely within the occupied cells. -/
set_option maxRecDepth 4096 in
private theorem exhaustive : covers obstructions = true := by
  unfold covers
  rw [computed]
  decide +kernel

public theorem no_cells (s : Finset ℕ) (p : ℕ → Point) (hs : s ⊆ Finset.range 20)
    (hc : s.card = 16) (hv : Valid p s) : False :=
  cover_impossible obstructions banned bounds exhaustive s p hs hc hv

end LeapsInBounds.Proofs.C16
