import LeapsInBounds.Proofs.Z35Cut

/-! Fourteen prices reduce the ordered population counts to eight cases. -/
namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Exact35
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

private def gridPrices : List Price :=
  [⟨⟨0, 0, -8, 0, 0, 0, 0⟩, ⟨12, 0, -12, -1, 0, 1, 0⟩, 0, 0, 0, 0, 0⟩,
   ⟨⟨360, 36, -100, -63, 9, 9, 0⟩, ⟨80, 8, -450, -14, 2, 2, 0⟩, 0, 0, 0, 0, 0⟩,
   ⟨⟨0, 0, -36, 0, 0, 0, 0⟩, ⟨30, 0, -2, -5, 0, 1, 0⟩, 0, 0, 0, 0, 0⟩,
   ⟨⟨0, 0, -70, 0, 0, 0, 0⟩, ⟨30, 0, 0, -10, 1, 0, 0⟩, 0, 0, 0, 0, 0⟩,
   ⟨⟨360, 36, -100, -84, 18, 12, 0⟩, ⟨60, 6, -600, -14, 3, 2, 0⟩, 0, 0, 0, 0, 0⟩,
   ⟨⟨36, 6, -2086, 0, 12, 6, 0⟩, ⟨1124, 80, -30, -296, 45, 20, 0⟩, -6, 0, 0, 0, 0⟩,
   ⟨⟨6048, 882, -1452, -504, 126, 252, 0⟩, ⟨2928, 427, -3597, -244, 61, 122, 0⟩, 0, 0, 0, 0, 0⟩,
   ⟨⟨870, 116, -2990, -174, 87, 58, 0⟩, ⟨3792, 528, -796, -400, 96, 132, 44⟩, 116, 0, 0, 0, 0⟩,
   ⟨⟨7320, 1159, -17044, -366, 183, 427, 0⟩, ⟨19560, 2639, -2834, -2484, 621, 815, 0⟩, -427, 0, 0, 0, 0⟩,
   ⟨⟨24096, 3765, -15381, -1506, 753, 1255, 502⟩, ⟨50400, 7840, -6786, -2240, 560, 1960, 280⟩, 251, 0, 0, 0, 0⟩,
   ⟨⟨2202, 342, -996, -150, 75, 114, 50⟩, ⟨4464, 720, -588, -144, 72, 180, 108⟩, 36, 0, 0, 0, 0⟩,
   ⟨⟨3624, 604, -5786, 0, 1208, 604, 0⟩, ⟨20250, 3150, 2366, -900, 225, 90, 810⟩, 0, 0, 0, 0, 0⟩,
   ⟨⟨180, 30, -44, 0, 12, 18, 0⟩, ⟨550, 90, 62, -10, 5, 4, 26⟩, -6, 0, 0, 0, 0⟩,
   ⟨⟨3410, 558, -78, -62, 31, 110, 76⟩, ⟨3740, 612, 0, -68, 34, 98, 106⟩, 0, 0, 0, 0, 0⟩]

def choices (h k : ℤ) : Prop :=
    (h = 6 ∧ k = 6) ∨
    (h = 7 ∧ k = 7) ∨
    (h = 8 ∧ k = 8) ∨
    (h = 9 ∧ k = 8) ∨
    (h = 9 ∧ k = 9) ∨
    (h = 10 ∧ k = 8) ∨
    (h = 10 ∧ k = 9) ∨
    (h = 10 ∧ k = 10)
instance (h k : ℤ) : Decidable (choices h k) := by unfold choices;infer_instance

private theorem prices_ok :
    gridPrices.all (fun p => applicable p allKinds allKinds) = true := by
  decide +kernel

private def asInt (i : ℕ) : ℤ := i
private def sizes := (List.range 36).map asInt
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

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Exact35
