import LeapsInBounds.Proofs.KissingNumber10Upper552.Imports
namespace LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
abbrev IPoly1 := List Int
abbrev IPoly2 := List IPoly1
abbrev IPoly3 := List IPoly2
noncomputable def eval1 (l : IPoly1) (z : ℝ) : ℝ := l.foldr (fun c acc => (c : ℝ) + z * acc) 0
noncomputable def eval2 (l : IPoly2) (y z : ℝ) : ℝ := l.foldr (fun r acc => eval1 r z + y * acc) 0
noncomputable def eval3 (l : IPoly3) (x y z : ℝ) : ℝ := l.foldr (fun s acc => eval2 s y z + x * acc) 0
noncomputable def detX (x y z : ℝ) : ℝ :=
  1 + 2 * (2*x-1) * (2*y-1) * (2*z-1) - (2*x-1)^2 - (2*y-1)^2 - (2*z-1)^2
end LeapsInBounds.Proofs.KissingNumber10Upper552.Cover
