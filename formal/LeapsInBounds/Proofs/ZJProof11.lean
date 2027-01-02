import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u81 : Link (spec 12) d12_3 d12_4 35 39 :=
  verify (jtrace% 12 3 35 39) (by decide +kernel) (by decide +kernel)

theorem u82 : Link (spec 12) d12_3 d12_4 39 46 :=
  verify (jtrace% 12 3 39 46) (by decide +kernel) (by decide +kernel)

theorem u83 : Link (spec 12) d12_3 d12_4 46 49 :=
  verify (jtrace% 12 3 46 49) (by decide +kernel) (by decide +kernel)

theorem u84 : Link (spec 12) d12_3 d12_4 49 52 :=
  verify (jtrace% 12 3 49 52) (by decide +kernel) (by decide +kernel)

theorem u85 : Link (spec 12) d12_4 d12_5 0 14 :=
  verify (jtrace% 12 4 0 14) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
