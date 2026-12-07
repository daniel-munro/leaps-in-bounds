module

public import LeapsInBounds.Proofs.MapFoldingPacked

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingThreeByThree

open Folding MapFoldingEnumeration MapFoldingPacked

set_option Elab.async false
set_option maxRecDepth 100000

private def table_3_3 : List (List Rule) :=
  [[],
   [],
   [],
   [⟨16, 65536, 1, 4096⟩, ⟨4096, 65536, 1, 16⟩],
   [⟨256, 1048576, 1, 4096⟩, ⟨256, 1048576, 16, 65536⟩, ⟨65536, 1048576, 16, 256⟩],
   [],
   [⟨65536, 268435456, 4096, 16777216⟩, ⟨16777216, 268435456, 1, 16⟩, ⟨16777216, 268435456, 4096, 65536⟩],
   [⟨1048576, 4294967296, 4096, 16777216⟩, ⟨1048576, 4294967296, 65536, 268435456⟩, ⟨268435456, 4294967296, 16, 256⟩, ⟨268435456, 4294967296, 65536, 1048576⟩]]

private theorem table_3_3_eq :
    ((schedule (rules 3 3) 1 8).map (·.map packRule)) = table_3_3 :=
  by decide +kernel

private def heights_3_3 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8]

private def branch_3_3 (h : ℕ) : ℕ :=
  packed table_3_3.tail (heights_3_3.erase h) (0 + h * 16) (16 * 16)

set_option maxHeartbeats 4000000 in
private theorem branch_3_3_at_1 : branch_3_3 1 = 39 := by rfl

set_option maxHeartbeats 4000000 in
private theorem branch_3_3_at_2 : branch_3_3 2 = 12 := by rfl

set_option maxHeartbeats 4000000 in
private theorem branch_3_3_at_3 : branch_3_3 3 = 14 := by rfl

set_option maxHeartbeats 4000000 in
private theorem branch_3_3_at_4 : branch_3_3 4 = 11 := by rfl

set_option maxHeartbeats 4000000 in
private theorem branch_3_3_at_5 : branch_3_3 5 = 11 := by rfl

set_option maxHeartbeats 4000000 in
private theorem branch_3_3_at_6 : branch_3_3 6 = 14 := by rfl

set_option maxHeartbeats 4000000 in
private theorem branch_3_3_at_7 : branch_3_3 7 = 12 := by rfl

set_option maxHeartbeats 4000000 in
private theorem branch_3_3_at_8 : branch_3_3 8 = 39 := by rfl

private theorem branches_3_3 : heights_3_3.map branch_3_3 = [39, 12, 14, 11, 11, 14, 12, 39] := by
  have hs : heights_3_3.map branch_3_3 = [branch_3_3 1, branch_3_3 2, branch_3_3 3, branch_3_3 4, branch_3_3 5, branch_3_3 6, branch_3_3 7, branch_3_3 8] := rfl
  rw [hs, branch_3_3_at_1, branch_3_3_at_2, branch_3_3_at_3, branch_3_3_at_4, branch_3_3_at_5, branch_3_3_at_6, branch_3_3_at_7, branch_3_3_at_8]

theorem exact_3_3 : count 3 3 = 1368 := by
  rw [count_packed 3 3 (by decide) (by decide), table_3_3_eq]
  have he : packed table_3_3 (List.range' 1 8) 0 16 = (heights_3_3.map branch_3_3).sum := by
    rw [show List.range' 1 8 = heights_3_3 by rfl,
      show table_3_3 = [] :: table_3_3.tail by rfl, packed_empty_step]
    rfl
  rw [he, branches_3_3]
  rfl

theorem upper_3_3 : UpperBound 3 3 1368 := Nat.le_of_eq exact_3_3

end LeapsInBounds.Proofs.MapFoldingThreeByThree
