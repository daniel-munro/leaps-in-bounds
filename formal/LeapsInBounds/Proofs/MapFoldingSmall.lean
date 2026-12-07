module

public import LeapsInBounds.Proofs.MapFoldingPacked

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingSmall

open Folding MapFoldingEnumeration MapFoldingPacked

set_option Elab.async false
set_option maxRecDepth 100000

private def table_2_2 : List (List Rule) :=
  [[],
   [],
   [⟨16, 4096, 1, 256⟩, ⟨256, 4096, 1, 16⟩]]

private theorem table_2_2_eq :
    ((schedule (rules 2 2) 1 3).map (·.map packRule)) = table_2_2 :=
  by decide +kernel

set_option maxHeartbeats 4000000 in
theorem exact_2_2 : count 2 2 = 8 := by
  rw [count_packed 2 2 (by decide) (by decide), table_2_2_eq]
  rfl

theorem upper_2_2 : UpperBound 2 2 8 := Nat.le_of_eq exact_2_2

private def table_2_3 : List (List Rule) :=
  [[],
   [],
   [],
   [⟨16, 65536, 1, 4096⟩, ⟨4096, 65536, 1, 16⟩],
   [⟨256, 1048576, 1, 4096⟩, ⟨256, 1048576, 16, 65536⟩, ⟨65536, 1048576, 16, 256⟩]]

private theorem table_2_3_eq :
    ((schedule (rules 2 3) 1 5).map (·.map packRule)) = table_2_3 :=
  by decide +kernel

set_option maxHeartbeats 4000000 in
theorem exact_2_3 : count 2 3 = 60 := by
  rw [count_packed 2 3 (by decide) (by decide), table_2_3_eq]
  rfl

theorem upper_2_3 : UpperBound 2 3 60 := Nat.le_of_eq exact_2_3

private def table_2_4 : List (List Rule) :=
  [[],
   [],
   [⟨256, 4096, 1, 16⟩],
   [],
   [⟨16, 1048576, 1, 65536⟩, ⟨65536, 1048576, 1, 16⟩, ⟨65536, 1048576, 256, 4096⟩],
   [⟨256, 16777216, 1, 65536⟩, ⟨256, 16777216, 16, 1048576⟩, ⟨1048576, 16777216, 16, 256⟩],
   [⟨4096, 268435456, 1, 65536⟩, ⟨4096, 268435456, 16, 1048576⟩, ⟨4096, 268435456, 256, 16777216⟩, ⟨16777216, 268435456, 1, 16⟩, ⟨16777216, 268435456, 256, 4096⟩, ⟨16777216, 268435456, 65536, 1048576⟩]]

private theorem table_2_4_eq :
    ((schedule (rules 2 4) 1 7).map (·.map packRule)) = table_2_4 :=
  by decide +kernel

private def heights_2_4 : List ℕ := [1, 2, 3, 4, 5, 6, 7]

private def branch_2_4 (h : ℕ) : ℕ :=
  packed table_2_4.tail (heights_2_4.erase h) (0 + h * 16) (16 * 16)

set_option maxHeartbeats 4000000 in
private theorem branch_2_4_at_1 : branch_2_4 1 = 14 := by rfl

set_option maxHeartbeats 4000000 in
private theorem branch_2_4_at_2 : branch_2_4 2 = 0 := by rfl

set_option maxHeartbeats 4000000 in
private theorem branch_2_4_at_3 : branch_2_4 3 = 6 := by rfl

set_option maxHeartbeats 4000000 in
private theorem branch_2_4_at_4 : branch_2_4 4 = 0 := by rfl

set_option maxHeartbeats 4000000 in
private theorem branch_2_4_at_5 : branch_2_4 5 = 6 := by rfl

set_option maxHeartbeats 4000000 in
private theorem branch_2_4_at_6 : branch_2_4 6 = 0 := by rfl

set_option maxHeartbeats 4000000 in
private theorem branch_2_4_at_7 : branch_2_4 7 = 14 := by rfl

private theorem branches_2_4 : heights_2_4.map branch_2_4 = [14, 0, 6, 0, 6, 0, 14] := by
  have hs : heights_2_4.map branch_2_4 = [branch_2_4 1, branch_2_4 2, branch_2_4 3, branch_2_4 4, branch_2_4 5, branch_2_4 6, branch_2_4 7] := rfl
  rw [hs, branch_2_4_at_1, branch_2_4_at_2, branch_2_4_at_3, branch_2_4_at_4, branch_2_4_at_5, branch_2_4_at_6, branch_2_4_at_7]

theorem exact_2_4 : count 2 4 = 320 := by
  rw [count_packed 2 4 (by decide) (by decide), table_2_4_eq]
  have he : packed table_2_4 (List.range' 1 7) 0 16 = (heights_2_4.map branch_2_4).sum := by
    rw [show List.range' 1 7 = heights_2_4 by rfl,
      show table_2_4 = [] :: table_2_4.tail by rfl, packed_empty_step]
    rfl
  rw [he, branches_2_4]
  rfl

theorem upper_2_4 : UpperBound 2 4 320 := Nat.le_of_eq exact_2_4

end LeapsInBounds.Proofs.MapFoldingSmall
