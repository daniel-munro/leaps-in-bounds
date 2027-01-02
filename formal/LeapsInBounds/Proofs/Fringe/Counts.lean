import LeapsInBounds.Proofs.Fringe.Cut

/-! Nine prices reduce the ordered population counts to three cases. -/
namespace LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
open Finset LeapsInBounds.Zarankiewicz
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

private def gridPrices : List Price :=
  [⟨⟨12, 0, -12, -1, 0, 1, 0⟩, ⟨0, 0, -5, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩,
   ⟨⟨0, 0, -56, 0, 0, 0, 0⟩, ⟨20, 0, 0, -8, 1, 0, 0⟩, 0, 0, 0, 0, 0⟩,
   ⟨⟨200, 20, -1128, -35, 5, 5, 0⟩, ⟨960, 96, -235, -168, 24, 24, 0⟩, 0, 0, 0, 0, 0⟩,
   ⟨⟨0, 0, -42, 5, 0, 1, 0⟩, ⟨36, 0, 1, -6, 0, 0, 0⟩, -6, 0, 0, 0, 0⟩,
   ⟨⟨1740, 232, -2374, -174, 29, 58, 0⟩, ⟨3840, 512, -974, -384, 64, 128, 0⟩, 0, 0, 0, 0, 0⟩,
   ⟨⟨720, 114, -5403, -24, 6, 30, 0⟩, ⟨3948, 348, -228, -813, 116, 87, 0⟩, -30, 0, 0, 0, 0⟩,
   ⟨⟨106560, 16872, -63714, -3552, 888, 4440, 0⟩, ⟨185700, 27180, 0, -11310, 1885, 1068, 0⟩, -2664, 0, 0, 0, 0⟩,
   ⟨⟨1560, 260, -524, 0, 0, 52, 0⟩, ⟨1830, 265, 169, -120, 20, 28, 0⟩, -52, 0, 0, 0, 0⟩,
   ⟨⟨30, 5, 7, 0, 0, 1, 0⟩, ⟨30, 5, 7, 0, 0, 1, 0⟩, 0, 0, 0, 0, 0⟩]

def choices (h k : ℤ) : Prop :=
    (h = 15 ∧ k = 15) ∨ (h = 16 ∧ k = 15) ∨ (h = 16 ∧ k = 16)
instance (h k : ℤ) : Decidable (choices h k) := by unfold choices;infer_instance

private theorem prices_ok :
    gridPrices.all (fun p => applicable p allKinds allKinds) = true := by
  decide +kernel

private def asInt (i : ℕ) : ℤ := i
private def sizes := (List.range 39).map asInt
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

end LeapsInBounds.Proofs.EdgeNeighborhood.Cycle.Fringe38
