import LeapsInBounds.Proofs.Rim.Cut

/-! Twelve prices reduce the ordered population counts to seven cases. -/
namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Rim37
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

private def gridPrices : List Price :=
  [⟨⟨0, 0, -6, 0, 0, 0, 0⟩, ⟨12, 0, -12, -1, 0, 1, 0⟩, 0, 0, 0, 0, 0⟩,
   ⟨⟨0, 0, -56, 0, 0, 0, 0⟩, ⟨20, 0, 0, -8, 1, 0, 0⟩, 0, 0, 0, 0, 0⟩,
   ⟨⟨360, 36, -96, -63, 9, 9, 0⟩, ⟨80, 8, -432, -14, 2, 2, 0⟩, 0, 0, 0, 0, 0⟩,
   ⟨⟨0, 0, -76, 0, 0, 0, 0⟩, ⟨66, 0, 6, -11, 0, 1, 0⟩, 0, 0, 0, 0, 0⟩,
   ⟨⟨1440, 192, -392, -144, 24, 48, 0⟩, ⟨660, 88, -938, -66, 11, 22, 0⟩, 0, 0, 0, 0, 0⟩,
   ⟨⟨240, 38, -17394, -12, 6, 14, 0⟩, ⟨6972, 328, -30, -2502, 417, 82, 0⟩, -14, 0, 0, 0, 0⟩,
   ⟨⟨2640, 418, -4656, -88, 22, 110, 0⟩, ⟨5796, 720, -524, -738, 123, 180, 0⟩, -66, 0, 0, 0, 0⟩,
   ⟨⟨6576, 822, -4422, -1096, 274, 274, 0⟩, ⟨16140, 2500, -5732, -686, 153, 654, 0⟩, 274, 0, 0, 0, 0⟩,
   ⟨⟨4680, 741, -900, -234, 117, 273, 0⟩, ⟨10074, 1607, -118, -216, 36, 105, 0⟩, -39, 0, 0, 0, 0⟩,
   ⟨⟨4680, 741, -900, -156, 39, 195, 0⟩, ⟨7266, 1139, -118, -216, 36, 105, 0⟩, -39, 0, 0, 0, 0⟩,
   ⟨⟨7320, 1159, -8862, -244, 61, 305, 0⟩, ⟨13320, 1851, -1028, -1476, 369, 555, 0⟩, -183, 0, 0, 0, 0⟩,
   ⟨⟨768, 120, -48, -32, 8, 32, 0⟩, ⟨1182, 192, -30, -20, 5, 20, 0⟩, 0, 0, 0, 0, 0⟩]

def choices (h k : ℤ) : Prop :=
    (h = 11 ∧ k = 11) ∨ (h = 12 ∧ k = 11) ∨ (h = 12 ∧ k = 12) ∨
    (h = 13 ∧ k = 12) ∨ (h = 13 ∧ k = 13) ∨ (h = 14 ∧ k = 13) ∨ (h = 14 ∧ k = 14)
instance (h k : ℤ) : Decidable (choices h k) := by unfold choices;infer_instance

private theorem prices_ok :
    gridPrices.all (fun p => applicable p allKinds allKinds) = true := by
  decide +kernel

private def asInt (i : ℕ) : ℤ := i
private def sizes := (List.range 38).map asInt
private def run (h k : ℤ) :=
  decide (h < k) || !(both gridPrices h k) || decide (choices h k)
private theorem grid_ok :
    sizes.all (fun h => sizes.all (fun k => run h k)) = true := by
  decide +kernel

private theorem sizes_mem (M : Grid) : pop M ∈ sizes := by
  have u := prange M
  simp only [sizes,List.mem_map,List.mem_range]
  refine ⟨(pop M).toNat, by omega, ?_⟩
  exact Int.toNat_of_nonneg u.1

theorem classified {M : Grid} (H : Candidate M) (ge : pop (flipBoard M) ≤ pop M) :
    choices (pop M) (pop (flipBoard M)) := by
  have g := List.all_eq_true.mp (List.all_eq_true.mp grid_ok _ (sizes_mem M)) _
    (sizes_mem (flipBoard M))
  have t := scan H gridPrices prices_ok
  simpa only [run,t,decide_eq_false (not_lt_of_ge ge),Bool.not_true,
    Bool.false_or,decide_eq_true_eq] using g

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Rim37
