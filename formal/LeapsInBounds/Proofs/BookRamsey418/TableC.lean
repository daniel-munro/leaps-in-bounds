module

public import LeapsInBounds.Proofs.BookRamsey418.Relabel
public import LeapsInBounds.Proofs.BookRamsey418.WitnessA
public import LeapsInBounds.Proofs.BookRamsey418.WitnessB
public import LeapsInBounds.Proofs.BookRamsey418.WitnessC
public import LeapsInBounds.Proofs.BookRamsey418.WitnessE
public import LeapsInBounds.Proofs.BookRamsey418.WitnessF

@[expose] public section

/-!
# Completing the neighbourhood table, part C
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem case33344 : ClosedCase 33344 := by
  refine by_table [] (by decide +kernel) ?_
  intro y hy
  simp at hy

theorem case33824 : ClosedCase 33824 := by
  refine by_table [] (by decide +kernel) ?_
  intro y hy
  simp at hy

theorem case42049 : ClosedCase 42049 := by
  refine by_table [] (by decide +kernel) ?_
  intro y hy
  simp at hy

theorem case42369 : ClosedCase 42369 := by
  refine by_table [24577, 24578, 90112, 90113, 90114] (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl
  · exact via_map 6382833189793156050 impossible9 (by decide +kernel)
  · exact via_map 5297764742514982050 impossible9 (by decide +kernel)
  · exact via_map 9437666885031899610 impossible20 (by decide +kernel)
  · exact via_map 11690162788777346415 impossible14 (by decide +kernel)
  · exact via_map 15149187887104283775 impossible14 (by decide +kernel)

theorem case42384 : ClosedCase 42384 := by
  refine by_table [8449, 16416, 16417, 16641, 16672, 16673, 24576, 24577, 24832, 24833, 73984, 81952, 81953, 82176, 82208, 90112, 90113] (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact via_map 4297227258789162885 impossible11 (by decide +kernel)
  · exact via_map 5297764710262971330 impossible17 (by decide +kernel)
  · exact via_map 5291876277072761550 impossible18 (by decide +kernel)
  · exact via_map 4382742870588714900 impossible11 (by decide +kernel)
  · exact via_map 6372756676339700415 impossible18 (by decide +kernel)
  · exact via_map 5078099258727715260 impossible23 (by decide +kernel)
  · exact via_map 5297764742475226050 impossible1 (by decide +kernel)
  · exact via_map 5291876276696638140 impossible10 (by decide +kernel)
  · exact via_map 13996547824507356495 impossible3 (by decide +kernel)
  · exact via_map 13172363786853045360 impossible12 (by decide +kernel)
  · exact via_map 11690168140062582405 impossible11 (by decide +kernel)
  · exact via_map 5297764741669919790 impossible18 (by decide +kernel)
  · exact via_map 6816276167584788930 impossible23 (by decide +kernel)
  · exact via_map 15149161347990021780 impossible11 (by decide +kernel)
  · exact via_map 5731207720270115250 impossible23 (by decide +kernel)
  · exact via_map 13608227837547402255 impossible4 (by decide +kernel)
  · exact via_map 13996547857506653295 impossible15 (by decide +kernel)

theorem case42390 : ClosedCase 42390 := by
  refine by_table [0, 65536] (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl
  · exact via_map 15829081902943790160 impossible0 (by decide +kernel)
  · exact via_map 15829081901583713550 impossible5 (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey418
