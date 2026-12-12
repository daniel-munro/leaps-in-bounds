module

public import LeapsInBounds.Proofs.C7.Case0
public import LeapsInBounds.Proofs.C7.Case1
public import LeapsInBounds.Proofs.C7.Case2
public import LeapsInBounds.Proofs.C7.Case3
public import LeapsInBounds.Proofs.C7.Case4
public import LeapsInBounds.Proofs.C7.Case5
public import LeapsInBounds.Proofs.C7.Case6
public import LeapsInBounds.Proofs.C7.Case7

namespace LeapsInBounds.Proofs.C7

/-- All possible vertical orders of the three pairs are excluded. -/
public theorem no_pattern {p : Fin 7 → Point} (h : Pattern p) : False := by
  rcases le_total (axis p 0 true) (axis p 1 true) with a | a <;>
    rcases le_total (axis p 2 true) (axis p 3 true) with b | b <;>
    rcases le_total (axis p 4 true) (axis p 5 true) with c | c
  · exact case0 h a b c
  · exact case4 h a b c
  · exact case2 h a b c
  · exact case6 h a b c
  · exact case1 h a b c
  · exact case5 h a b c
  · exact case3 h a b c
  · exact case7 h a b c

end LeapsInBounds.Proofs.C7
