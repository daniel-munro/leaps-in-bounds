module

@[expose] public section

namespace LeapsInBounds.Proofs.TernaryPoolSearch

/-- Open Hamming neighborhood for a word written as a base-three numeral. -/
def adj (m x : Nat) : List Nat :=
  (List.range (3^m)).filter fun y =>
    ((List.range m).filter fun k => x / 3^k % 3 != y / 3^k % 3).length == 1

end LeapsInBounds.Proofs.TernaryPoolSearch
