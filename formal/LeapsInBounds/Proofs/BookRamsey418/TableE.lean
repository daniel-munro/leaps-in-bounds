module

public import LeapsInBounds.Proofs.BookRamsey418.Relabel
public import LeapsInBounds.Proofs.BookRamsey418.WitnessB
public import LeapsInBounds.Proofs.BookRamsey418.WitnessC
public import LeapsInBounds.Proofs.BookRamsey418.WitnessD
public import LeapsInBounds.Proofs.BookRamsey418.WitnessE
public import LeapsInBounds.Proofs.BookRamsey418.WitnessF

@[expose] public section

/-!
# Completing the neighbourhood table, part E
-/

namespace LeapsInBounds.Proofs.BookRamsey418

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem case32768 : ClosedCase 32768 := by
  refine by_table [] (by decide +kernel) ?_
  intro y hy
  simp at hy

theorem case41984 : ClosedCase 41984 := by
  refine by_table [37217, 37474] (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl
  · exact via_map 7841641245631410420 impossible7 (by decide +kernel)
  · exact via_map 8994562750238253300 impossible7 (by decide +kernel)

theorem case42048 : ClosedCase 42048 := by
  refine by_table [] (by decide +kernel) ?_
  intro y hy
  simp at hy

theorem case42066 : ClosedCase 42066 := by
  refine by_table [4101, 32773, 36865, 36868, 36869, 66816, 69637, 98309, 102400, 102401, 102404, 102405] (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact via_map 13412777343039072405 impossible6 (by decide +kernel)
  · exact via_map 14786076149374027380 impossible6 (by decide +kernel)
  · exact via_map 8522377268639673795 impossible6 (by decide +kernel)
  · exact via_map 10976522397635697330 impossible6 (by decide +kernel)
  · exact via_map 4450324022482502790 impossible13 (by decide +kernel)
  · exact via_map 13777006980560360775 impossible6 (by decide +kernel)
  · exact via_map 4517614198255388565 impossible13 (by decide +kernel)
  · exact via_map 3369182054923635060 impossible13 (by decide +kernel)
  · exact via_map 9173995748187030315 impossible6 (by decide +kernel)
  · exact via_map 12455587808202277110 impossible13 (by decide +kernel)
  · exact via_map 15829081897255063800 impossible13 (by decide +kernel)
  · exact via_map 16049882538357192000 impossible16 (by decide +kernel)

theorem case42113 : ClosedCase 42113 := by
  refine by_table [] (by decide +kernel) ?_
  intro y hy
  simp at hy

theorem case42372 : ClosedCase 42372 := by
  refine by_table [4609, 8210, 8450, 8464, 8466, 70144, 73984] (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact via_map 15249519015870436470 impossible21 (by decide +kernel)
  · exact via_map 9615265945288426155 impossible21 (by decide +kernel)
  · exact via_map 14101102141684155495 impossible21 (by decide +kernel)
  · exact via_map 10763682823501238970 impossible21 (by decide +kernel)
  · exact via_map 3077044996017489270 impossible25 (by decide +kernel)
  · exact via_map 12399205800797595465 impossible7 (by decide +kernel)
  · exact via_map 13624167303230842440 impossible7 (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey418
