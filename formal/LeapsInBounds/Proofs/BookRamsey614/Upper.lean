module

public import LeapsInBounds.Proofs.BookRamsey614.Check4
public import LeapsInBounds.Proofs.BookRamsey614.Completeness
public import LeapsInBounds.Proofs.BookRamsey614.Shape

@[expose] public section

/-!
# An upper bound of 41 for six pages against fourteen
-/

namespace LeapsInBounds.Proofs.BookRamsey614

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

open LeapsInBounds.BookRamsey

theorem empty (c : ℕ) (b : c ≤ 4) : candidates c = [] := by
  interval_cases c
  · exact none0
  · exact none1
  · exact none2
  · exact none3
  · exact none4

/-- The induced graph at a suitable maximum-degree vertex has order
18 and is triangle-free. Exterior contacts to a rectangle constrain
its common-neighbour counts. This leaves five types, each excluded
by the verified row enumeration. -/
theorem impossible (A : Graph) (h : Avoiding 5 13 A) : False := by
  obtain ⟨o,r⟩ := (base_frame h).choose
  obtain ⟨c,f,m⟩ := r.chooseMark
  obtain ⟨g,hg⟩ := complete_search (m.layout r)
  rw [empty _ m.type] at hg
  contradiction

theorem book_ramsey_6_14_upper : UpperBound 6 14 41 :=
  upperBound_of_no_avoiding (r:=5) (b:=13) (by decide) (by decide) impossible
end LeapsInBounds.Proofs.BookRamsey614
