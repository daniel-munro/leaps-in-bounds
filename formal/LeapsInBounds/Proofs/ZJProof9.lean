import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u71 : Link (spec 12) d12_2 d12_3 6 9 :=
  verify (jtrace% 12 2 6 9) (by decide +kernel) (by decide +kernel)

theorem u72 : Link (spec 12) d12_2 d12_3 9 12 :=
  verify (jtrace% 12 2 9 12) (by decide +kernel) (by decide +kernel)

theorem u73 : Link (spec 12) d12_2 d12_3 12 14 :=
  verify (jtrace% 12 2 12 14) (by decide +kernel) (by decide +kernel)

theorem u74 : Link (spec 12) d12_2 d12_3 14 17 :=
  verify (jtrace% 12 2 14 17) (by decide +kernel) (by decide +kernel)

theorem u75 : Link (spec 12) d12_2 d12_3 17 20 :=
  verify (jtrace% 12 2 17 20) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
