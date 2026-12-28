import LeapsInBounds.Proofs.Geo.Match
import LeapsInBounds.Proofs.C1584.Align

namespace C1584.StarTable
open ClassThree
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536

/-- The shared rows are present at every star index. -/
theorem matchesShared (z : Fin 13) (p : Nat) (hp : p < width z) (i : Fin 7) :
    Matches (data z) p z (fun j => (Packed.representatives 2)[j.val]?.getD 0) i.val := by
  have h : ∀ z : Fin 13, ∀ i : Fin 7,
      ((Packed.representatives 2)[z.val]?.getD 0).testBit i.val = true →
      ∃ r ∈ data z, ∀ j : Fin 12,
        ((Packed.representatives 2)[(z.succAbove j).val]?.getD 0).testBit i.val = true →
          col r j = ones (width z) := by decide +kernel
  intro m
  obtain ⟨r,hr,w⟩ := h z i m
  refine ⟨r,hr,fun j hj => ?_⟩
  rw [w j hj,ones,Nat.testBit_two_pow_sub_one,decide_eq_true hp]

end C1584.StarTable
