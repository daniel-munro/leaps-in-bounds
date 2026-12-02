import LeapsInBounds.Proofs.CapSetExact.FourDefs

namespace LeapsInBounds.Proofs.CapSetExact.Internal.Four
open LeapsInBounds.Proofs.CapSetExact.CapMask

/-- The four frame bits have indices 0, 1, 3 and 9. -/
abbrev frameMask : ℕ := 523

/-- These are the only possible new points once the frame and its six pair completions are removed. -/
def extras : List ℕ := [4,5,7,10,11,12,13,14,15,16,17,19,21,22,23,25,26]

/-- Enumerate the masks formed by choosing exactly k entries from the given list. -/
def picks : ℕ → List ℕ → List ℕ
  | 0, _ => [0]
  | _+1, [] => []
  | k+1, i::rest => (picks k rest).map (fun m => 2^i ||| m) ++ picks (k+1) rest

/-- Matrices are stored by the base-three encodings of their three columns. -/
abbrev Columns := Fin 27 × Fin 27 × Fin 27

/-- Apply the matrix to an actual board point, using arithmetic in the board's field. -/
def linear (c : Columns) (p : Point 3) : Point 3 := fun k =>
  p 0 * index.symm c.1 k + p 1 * index.symm c.2.1 k + p 2 * index.symm c.2.2 k

/-- A cap containing the standard affine frame is a linear image of the paraboloid. -/
def FrameClassification : Prop :=
  ∀ s : Finset (Point 3), LeapsInBounds.CapSet.IsCap s → s.card = 9 → points 3 frameMask ⊆ s →
    ∃ c : Columns, Function.Bijective (linear c) ∧ (points 3 paraboloid).image (linear c) = s

end LeapsInBounds.Proofs.CapSetExact.Internal.Four
