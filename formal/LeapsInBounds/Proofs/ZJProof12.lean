import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u86 : Link (spec 12) d12_4 d12_5 14 23 :=
  verify (jtrace% 12 4 14 23) (by decide +kernel) (by decide +kernel)

theorem u87 : Link (spec 12) d12_4 d12_5 23 33 :=
  verify (jtrace% 12 4 23 33) (by decide +kernel) (by decide +kernel)

theorem u88 : Link (spec 12) d12_4 d12_5 33 40 :=
  verify (jtrace% 12 4 33 40) (by decide +kernel) (by decide +kernel)

theorem u89 : Link (spec 12) d12_4 d12_5 40 46 :=
  verify (jtrace% 12 4 40 46) (by decide +kernel) (by decide +kernel)

theorem u90 : Link (spec 12) d12_4 d12_5 46 53 :=
  verify (jtrace% 12 4 46 53) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
