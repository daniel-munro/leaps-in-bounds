module

public import LeapsInBounds.Statements.CoveringDesign
public import Mathlib.Data.Finset.Powerset

/-!
R. Belic's 1997 covering on the labels 0 through 16.
The kernel checks both the sizes and the finite coverage test.
-/

@[expose] public section

open Finset LeapsInBounds.CoveringDesign
namespace C1794
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000

def blocks : Finset (Finset (Fin 17)) :=
  {{2, 3, 6, 7, 10, 11, 14, 15, 16},
   {0, 1, 4, 5, 8, 9, 12, 13, 14},
   {2, 3, 4, 5, 10, 11, 12, 13, 15},
   {0, 1, 2, 3, 8, 9, 10, 11, 16},
   {0, 1, 6, 7, 8, 9, 14, 15, 16},
   {0, 2, 3, 5, 8, 10, 11, 13, 14},
   {0, 1, 2, 5, 8, 9, 10, 12, 15},
   {1, 3, 4, 5, 8, 10, 12, 13, 16},
   {4, 5, 6, 7, 12, 13, 14, 15, 16},
   {1, 2, 3, 4, 9, 10, 11, 12, 14},
   {0, 1, 3, 4, 8, 9, 11, 13, 15},
   {0, 2, 4, 5, 9, 11, 12, 13, 16},
   {0, 1, 2, 3, 4, 5, 14, 15, 16},
   {0, 4, 6, 7, 9, 10, 11, 13, 14},
   {2, 4, 6, 7, 8, 9, 11, 12, 15},
   {0, 3, 6, 7, 8, 11, 12, 13, 16},
   {2, 3, 8, 9, 12, 13, 14, 15, 16},
   {1, 5, 6, 7, 8, 10, 11, 12, 14},
   {0, 1, 2, 5, 6, 7, 11, 13, 15},
   {1, 3, 4, 5, 6, 7, 9, 11, 16},
   {0, 1, 10, 11, 12, 13, 14, 15, 16},
   {0, 2, 3, 5, 6, 7, 9, 12, 14},
   {3, 5, 6, 7, 8, 9, 10, 13, 15},
   {0, 2, 4, 5, 6, 7, 8, 10, 16},
   {4, 5, 8, 9, 10, 11, 14, 15, 16},
   {1, 2, 3, 4, 6, 7, 8, 13, 14},
   {0, 1, 3, 4, 6, 7, 10, 12, 15},
   {1, 2, 6, 7, 9, 10, 12, 13, 16}}

theorem blockCount : blocks.card = 28 := by decide +kernel

attribute [-instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype in
theorem blockSize : ∀ b ∈ blocks, b.card = 9 := by
  unfold blocks
  decide +kernel

/- Bit k records whether block k contains the point. The membership test
below connects every bit position to an actual block in the witness. -/
def incidenceMask (i : Fin 17) : ℕ :=
  match i.val with
  | 0 => 78953594
  | 1 => 236852954
  | 2 => 178608749
  | 3 => 107583149
  | 4 => 126386054
  | 5 => 32381414
  | 6 => 250536209
  | 7 => 250536209
  | 8 => 63161594
  | 9 => 157904474
  | 10 => 231875309
  | 11 => 18804269
  | 12 => 204721094
  | 13 => 173387174
  | 14 => 53687091
  | 15 => 89478485
  | _ => 161061273

theorem mask_correct : ∀ k : Fin 28, ∃ b ∈ blocks,
    ∀ i : Fin 17, (incidenceMask i).testBit k.val = true → i ∈ b := by
  decide +kernel

def commonMask (T : Finset (Fin 17)) := T.fold (fun (x y : ℕ) => x &&& y) (2^28 - 1 : ℕ) incidenceMask

attribute [-instance] Fintype.decidableForallFintype in
theorem mask_nonzero : ∀ T ∈ (univ : Finset (Fin 17)).powersetCard 4, commonMask T ≠ 0 := by
  decide +kernel

theorem finiteCover :
    ∀ T ∈ (univ : Finset (Fin 17)).powersetCard 4, ∃ b ∈ blocks, T ⊆ b := by
  intro T ht
  obtain ⟨k,hk⟩ := Nat.exists_testBit_of_ne_zero (mask_nonzero T ht)
  have parts : (2^28 - 1 : ℕ).testBit k = true ∧ ∀ i ∈ T, (incidenceMask i).testBit k = true :=
    (fold_op_rel_iff_and (op := (fun (x y : ℕ) => x &&& y)) (r := fun i (n : ℕ) => n.testBit i = true)
      (c := k) (s := T) (b := (2^28 - 1 : ℕ)) (f := incidenceMask)
      (by intro i y z; rw [Nat.testBit_and,Bool.and_eq_true_iff])).mp hk
  have bound : k < 28 := by
    by_contra! large
    have le : 2^28 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) large
    have no := Nat.testBit_lt_two_pow (i:=k) (x:=2^28-1) (by omega)
    rw [parts.1] at no
    contradiction
  obtain ⟨b,hb,hit⟩ := mask_correct ⟨k,bound⟩
  exact ⟨b,hb,fun i hi => hit i (parts.2 i hi)⟩

theorem isCover : IsCovering 17 9 4 blocks := by
  refine ⟨blockSize, ?_⟩
  intro T hT
  exact finiteCover T (mem_powersetCard.mpr ⟨subset_univ _, hT⟩)

theorem upper : UpperBound 17 9 4 28 :=
  ⟨blocks, isCover, blockCount.le⟩

end C1794
