module

public import LeapsInBounds.Proofs.BookRamsey720.Linear
public import LeapsInBounds.Proofs.BookRamsey720.Three
public import LeapsInBounds.Proofs.BookRamsey720.Five

@[expose] public section

/-!
# R(B₇,B₂₀) ≤ 55
-/

namespace LeapsInBounds.Proofs.BookRamsey720

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

/-- The degree and walk counts leave one, three or five low vertices.
The one-vertex case is ruled out by a trace estimate and the others
by double counting inside the two degree classes. -/
theorem impossible (A : Graph) (h : Avoiding 6 19 A) : False := by
  rcases mass_cases h with m|m|⟨m,t⟩
  · exact one h m
  · exact three h m
  exact five h m t

theorem book_ramsey_7_20_upper : LeapsInBounds.BookRamsey.UpperBound 7 20 55 :=
  upperBound_of_no_avoiding (r:=6) (b:=19) (by decide) (by decide) impossible

end LeapsInBounds.Proofs.BookRamsey720
