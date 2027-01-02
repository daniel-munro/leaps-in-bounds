module

public import LeapsInBounds.Proofs.BookRamsey418.Relabel
public import LeapsInBounds.Proofs.BookRamsey418.WitnessB
public import LeapsInBounds.Proofs.BookRamsey418.WitnessC
public import LeapsInBounds.Proofs.BookRamsey418.WitnessE
public import LeapsInBounds.Proofs.BookRamsey418.WitnessF

@[expose] public section

/-!
# Completing the neighbourhood table, part B
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem case33792 : ClosedCase 33792 := by
  refine by_table [] (by decide +kernel) ?_
  intro y hy
  simp at hy

theorem case41088 : ClosedCase 41088 := by
  refine by_table [] (by decide +kernel) ?_
  intro y hy
  simp at hy

theorem case42000 : ClosedCase 42000 := by
  refine by_table [] (by decide +kernel) ?_
  intro y hy
  simp at hy

theorem case42064 : ClosedCase 42064 := by
  refine by_table [102404, 102405] (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl
  · exact via_map 3660760104539885460 impossible6 (by decide +kernel)
  · exact via_map 16010757147168626580 impossible13 (by decide +kernel)

theorem case42112 : ClosedCase 42112 := by
  refine by_table [24598, 24838, 24854] (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl
  · exact via_map 9604331901218442210 impossible21 (by decide +kernel)
  · exact via_map 14064092815584233460 impossible21 (by decide +kernel)
  · exact via_map 12890359686150723060 impossible25 (by decide +kernel)

theorem case42130 : ClosedCase 42130 := by
  refine by_table [4101, 5121, 16389, 16404, 16644, 16656, 16660, 20481, 20484, 20485, 66816, 69637, 70656, 70657, 82176, 82192, 86016, 86017] (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact via_map 15612609086862168165 impossible20 (by decide +kernel)
  · exact via_map 15612609086862168165 impossible19 (by decide +kernel)
  · exact via_map 3292627958796153960 impossible9 (by decide +kernel)
  · exact via_map 5291876256563966700 impossible22 (by decide +kernel)
  · exact via_map 3292627924167980280 impossible22 (by decide +kernel)
  · exact via_map 11270047367399920035 impossible19 (by decide +kernel)
  · exact via_map 4384847049931387110 impossible24 (by decide +kernel)
  · exact via_map 11270047371678110115 impossible20 (by decide +kernel)
  · exact via_map 5291876277770367660 impossible9 (by decide +kernel)
  · exact via_map 4382770028071945350 impossible14 (by decide +kernel)
  · exact via_map 2004932708061431640 impossible9 (by decide +kernel)
  · exact via_map 4517631786414901125 impossible14 (by decide +kernel)
  · exact via_map 10756971915279329970 impossible8 (by decide +kernel)
  · exact via_map 4564227319395103260 impossible26 (by decide +kernel)
  · exact via_map 15216732930576868980 impossible8 (by decide +kernel)
  · exact via_map 6862257479223964680 impossible26 (by decide +kernel)
  · exact via_map 10666764073403527740 impossible9 (by decide +kernel)
  · exact via_map 12455587808202277110 impossible14 (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey418
