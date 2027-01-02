module

public import LeapsInBounds.Proofs.BookRamsey418.Relabel
public import LeapsInBounds.Proofs.BookRamsey418.WitnessA
public import LeapsInBounds.Proofs.BookRamsey418.WitnessB
public import LeapsInBounds.Proofs.BookRamsey418.WitnessC
public import LeapsInBounds.Proofs.BookRamsey418.WitnessE
public import LeapsInBounds.Proofs.BookRamsey418.WitnessF

@[expose] public section

/-!
# Completing the neighbourhood table, part F
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem case0 : ClosedCase 0 := by
  refine by_table [] (by decide +kernel) ?_
  intro y hy
  simp at hy

theorem case33280 : ClosedCase 33280 := by
  refine by_table [] (by decide +kernel) ?_
  intro y hy
  simp at hy

theorem case33345 : ClosedCase 33345 := by
  refine by_table [] (by decide +kernel) ?_
  intro y hy
  simp at hy

theorem case41040 : ClosedCase 41040 := by
  refine by_table [] (by decide +kernel) ?_
  intro y hy
  simp at hy

theorem case41104 : ClosedCase 41104 := by
  refine by_table [24660, 24912, 24916] (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl
  · exact via_map 10728990450652134450 impossible21 (by decide +kernel)
  · exact via_map 8427653163317570595 impossible21 (by decide +kernel)
  · exact via_map 14064085332653004015 impossible25 (by decide +kernel)

theorem case42368 : ClosedCase 42368 := by
  refine by_table [24594, 24833, 24834, 24848, 24849, 24850, 90114] (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact via_map 5297764757547367650 impossible22 (by decide +kernel)
  · exact via_map 4450314452655468420 impossible8 (by decide +kernel)
  · exact via_map 14101102141684155495 impossible22 (by decide +kernel)
  · exact via_map 10590290452185625005 impossible19 (by decide +kernel)
  · exact via_map 17484048849919564110 impossible26 (by decide +kernel)
  · exact via_map 15148450839746872815 impossible24 (by decide +kernel)
  · exact via_map 14101102135241704695 impossible9 (by decide +kernel)

theorem case42388 : ClosedCase 42388 := by
  refine by_table [256, 8192, 8193, 8448, 65536, 65792, 73728, 73729, 73984] (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact via_map 4441044837056579910 impossible1 (by decide +kernel)
  · exact via_map 6372756681171541035 impossible1 (by decide +kernel)
  · exact via_map 3230129999951974470 impossible4 (by decide +kernel)
  · exact via_map 14676425380605805830 impossible3 (by decide +kernel)
  · exact via_map 4382743230848239950 impossible2 (by decide +kernel)
  · exact via_map 4450297483474560660 impossible10 (by decide +kernel)
  · exact via_map 6382850777415805890 impossible10 (by decide +kernel)
  · exact via_map 14676425374449291510 impossible15 (by decide +kernel)
  · exact via_map 3444473181513470100 impossible12 (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey418
