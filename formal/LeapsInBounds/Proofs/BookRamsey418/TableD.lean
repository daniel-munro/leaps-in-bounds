module

public import LeapsInBounds.Proofs.BookRamsey418.Relabel
public import LeapsInBounds.Proofs.BookRamsey418.WitnessB
public import LeapsInBounds.Proofs.BookRamsey418.WitnessC
public import LeapsInBounds.Proofs.BookRamsey418.WitnessE
public import LeapsInBounds.Proofs.BookRamsey418.WitnessF

@[expose] public section

/-!
# Completing the neighbourhood table, part D
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem case33825 : ClosedCase 33825 := by
  refine by_table [] (by decide +kernel) ?_
  intro y hy
  simp at hy

theorem case41024 : ClosedCase 41024 := by
  refine by_table [] (by decide +kernel) ?_
  intro y hy
  simp at hy

theorem case41089 : ClosedCase 41089 := by
  refine by_table [] (by decide +kernel) ?_
  intro y hy
  simp at hy

theorem case42017 : ClosedCase 42017 := by
  refine by_table [102406] (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl
  · exact via_map 15714152826035017560 impossible13 (by decide +kernel)

theorem case42240 : ClosedCase 42240 := by
  refine by_table [24849, 25106, 33121, 33378, 36961, 36962, 37153, 37185, 37216, 37217, 37218, 37410, 37442, 37472, 37473, 37474] (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact via_map 13417943123230683285 impossible8 (by decide +kernel)
  · exact via_map 13418224598207389845 impossible8 (by decide +kernel)
  · exact via_map 14787036297840980100 impossible8 (by decide +kernel)
  · exact via_map 14787317772817686660 impossible8 (by decide +kernel)
  · exact via_map 6814091576893077210 impossible11 (by decide +kernel)
  · exact via_map 6814091576893073370 impossible11 (by decide +kernel)
  · exact via_map 12337080307879473285 impossible8 (by decide +kernel)
  · exact via_map 15867899112923820180 impossible8 (by decide +kernel)
  · exact via_map 5733228761006044860 impossible11 (by decide +kernel)
  · exact via_map 3610705641004681455 impossible12 (by decide +kernel)
  · exact via_map 12843172842070967535 impossible23 (by decide +kernel)
  · exact via_map 12337361782856179845 impossible8 (by decide +kernel)
  · exact via_map 15868180587900526740 impossible8 (by decide +kernel)
  · exact via_map 5733228761006041020 impossible11 (by decide +kernel)
  · exact via_map 15148450839746872830 impossible23 (by decide +kernel)
  · exact via_map 3610705645031213295 impossible12 (by decide +kernel)

theorem case42370 : ClosedCase 42370 := by
  refine by_table [4609, 16402, 16642, 16656, 16658, 70144, 82176] (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact via_map 15105965746951903350 impossible21 (by decide +kernel)
  · exact via_map 5291876273743835820 impossible21 (by decide +kernel)
  · exact via_map 12809131998578296935 impossible21 (by decide +kernel)
  · exact via_map 6440293151955604170 impossible21 (by decide +kernel)
  · exact via_map 3080984683547724150 impossible25 (by decide +kernel)
  · exact via_map 12336153211349034885 impossible7 (by decide +kernel)
  · exact via_map 14786076215946045060 impossible7 (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey418
