module
public import LeapsInBounds.Proofs.FourTen.Reduce
public import LeapsInBounds.Proofs.FourTen.Enumeration

/-!
# Nine quaternary centers cannot cover at length seven and radius four

`Choice` supplies the disjoint starting classes, using a small rainbow
matching lemma. `Slice` and `Projection` retain the response to changing
one symbol. `Enumeration` closes the projected cases. All finite checks
are carried out by the Lean kernel.
-/
namespace LeapsInBounds.Proofs.FourTen

/-- Every quaternary covering code of length seven and radius four
has at least ten words. -/
public theorem lower : LeapsInBounds.CoveringCode.LowerBound 4 7 4 10 :=
  reduction enumeration

#print axioms lower
end LeapsInBounds.Proofs.FourTen
