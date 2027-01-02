import LeapsInBounds.Proofs.RamseyThreeSix336Final

namespace LeapsInBounds.Proofs.JointDegree
open LeapsInBounds.Proofs.RamseyCounting LeapsInBounds.Proofs.RamseyPoints
set_option maxRecDepth 50000

theorem next_if (h7 : Ramsey.UpperBound 3 7 23) : ThreeColorRamsey.UpperBound 3 3 7 130 := by
  apply toUpper3
  apply step (D := ![22,22,84]) (by decide) _ (by decide +kernel)
  intro i
  have red : Bound ![2,3,7] 23 := drop2 (ofUpper2 h7)
  have blue : Bound ![3,2,7] 23 := by
    apply perm (Equiv.swap 0 1)
    convert red using 1
    funext j
    obtain rfl|rfl|rfl := (show ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 by decide) j
    all_goals rfl
  obtain rfl|rfl|rfl := (show ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 by decide) i
  · convert red using 1
    funext j
    obtain rfl|rfl|rfl := (show ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 by decide) j
    all_goals rfl
  · convert blue using 1
    funext j
    obtain rfl|rfl|rfl := (show ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 by decide) j
    all_goals rfl
  · convert c336.good using 1
    funext j
    obtain rfl|rfl|rfl := (show ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 by decide) j
    all_goals rfl

end LeapsInBounds.Proofs.JointDegree
