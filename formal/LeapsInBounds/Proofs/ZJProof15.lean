import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u101 : Link (spec 12) d12_5 d12_6 0 30 :=
  verify (jtrace% 12 5 0 30) (by decide +kernel) (by decide +kernel)

theorem u102 : Link (spec 12) d12_5 d12_6 30 46 :=
  verify (jtrace% 12 5 30 46) (by decide +kernel) (by decide +kernel)

theorem u103 : Link (spec 12) d12_5 d12_6 46 63 :=
  verify (jtrace% 12 5 46 63) (by decide +kernel) (by decide +kernel)

theorem u104 : Link (spec 12) d12_5 d12_6 63 79 :=
  verify (jtrace% 12 5 63 79) (by decide +kernel) (by decide +kernel)

theorem u105 : Link (spec 12) d12_5 d12_6 79 90 :=
  verify (jtrace% 12 5 79 90) (by decide +kernel) (by decide +kernel)

theorem u106 : Link (spec 12) d12_5 d12_6 90 98 :=
  verify (jtrace% 12 5 90 98) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
