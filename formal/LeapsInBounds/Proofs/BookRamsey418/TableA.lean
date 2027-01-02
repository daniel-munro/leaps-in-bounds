module

public import LeapsInBounds.Proofs.BookRamsey418.Relabel
public import LeapsInBounds.Proofs.BookRamsey418.WitnessB
public import LeapsInBounds.Proofs.BookRamsey418.WitnessC
public import LeapsInBounds.Proofs.BookRamsey418.WitnessE
public import LeapsInBounds.Proofs.BookRamsey418.WitnessF

@[expose] public section

/-!
# Completing the neighbourhood table, part A
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem case32800 : ClosedCase 32800 := by
  refine by_table [] (by decide +kernel) ?_
  intro y hy
  simp at hy

theorem case40960 : ClosedCase 40960 := by
  refine by_table [] (by decide +kernel) ?_
  intro y hy
  simp at hy

theorem case41025 : ClosedCase 41025 := by
  refine by_table [] (by decide +kernel) ?_
  intro y hy
  simp at hy

theorem case42016 : ClosedCase 42016 := by
  refine by_table [102406] (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl
  · exact via_map 1350485792883560280 impossible6 (by decide +kernel)

theorem case42080 : ClosedCase 42080 := by
  refine by_table [5377, 5392, 32789, 33029, 33045, 36884, 36885, 37121, 37124, 37125, 37136, 37140, 98309, 98324, 98564, 98580, 102404, 102405] (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact via_map 2068263650139855270 impossible22 (by decide +kernel)
  · exact via_map 13988096524975400025 impossible8 (by decide +kernel)
  · exact via_map 9098837567816713170 impossible19 (by decide +kernel)
  · exact via_map 14329067714534535240 impossible19 (by decide +kernel)
  · exact via_map 3372416664472211700 impossible24 (by decide +kernel)
  · exact via_map 11134874406168080685 impossible19 (by decide +kernel)
  · exact via_map 9956282040695871750 impossible26 (by decide +kernel)
  · exact via_map 6088595566223024835 impossible8 (by decide +kernel)
  · exact via_map 13773065247448405380 impossible19 (by decide +kernel)
  · exact via_map 3424223838863143230 impossible26 (by decide +kernel)
  · exact via_map 8433540620388909930 impossible22 (by decide +kernel)
  · exact via_map 15713829032448952680 impossible24 (by decide +kernel)
  · exact via_map 9098837567816713170 impossible20 (by decide +kernel)
  · exact via_map 6793409038238073645 impossible19 (by decide +kernel)
  · exact via_map 14925408392832899400 impossible19 (by decide +kernel)
  · exact via_map 16011082962088428900 impossible24 (by decide +kernel)
  · exact via_map 13773065247448405380 impossible20 (by decide +kernel)
  · exact via_map 16053945338460410100 impossible14 (by decide +kernel)

theorem case42128 : ClosedCase 42128 := by
  refine by_table [24596, 24833, 24836, 24848, 24852] (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl
  · exact via_map 5297764774727236770 impossible21 (by decide +kernel)
  · exact via_map 2584135357327339380 impossible7 (by decide +kernel)
  · exact via_map 12767075640239802360 impossible21 (by decide +kernel)
  · exact via_map 717607838497717290 impossible21 (by decide +kernel)
  · exact via_map 14024688450138495480 impossible25 (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey418
