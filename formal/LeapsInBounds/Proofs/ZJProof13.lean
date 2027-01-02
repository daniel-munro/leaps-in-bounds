import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u91 : Link (spec 12) d12_4 d12_5 53 58 :=
  verify (jtrace% 12 4 53 58) (by decide +kernel) (by decide +kernel)

theorem u92 : Link (spec 12) d12_4 d12_5 58 64 :=
  verify (jtrace% 12 4 58 64) (by decide +kernel) (by decide +kernel)

theorem u93 : Link (spec 12) d12_4 d12_5 64 67 :=
  verify (jtrace% 12 4 64 67) (by decide +kernel) (by decide +kernel)

theorem u94 : Link (spec 12) d12_4 d12_5 67 76 :=
  verify (jtrace% 12 4 67 76) (by decide +kernel) (by decide +kernel)

theorem u95 : Link (spec 12) d12_4 d12_5 76 82 :=
  verify (jtrace% 12 4 76 82) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
