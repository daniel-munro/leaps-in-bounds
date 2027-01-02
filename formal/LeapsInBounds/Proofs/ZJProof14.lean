import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u96 : Link (spec 12) d12_4 d12_5 82 85 :=
  verify (jtrace% 12 4 82 85) (by decide +kernel) (by decide +kernel)

theorem u97 : Link (spec 12) d12_4 d12_5 85 90 :=
  verify (jtrace% 12 4 85 90) (by decide +kernel) (by decide +kernel)

theorem u98 : Link (spec 12) d12_4 d12_5 90 93 :=
  verify (jtrace% 12 4 90 93) (by decide +kernel) (by decide +kernel)

theorem u99 : Link (spec 12) d12_4 d12_5 93 96 :=
  verify (jtrace% 12 4 93 96) (by decide +kernel) (by decide +kernel)

theorem u100 : Link (spec 12) d12_4 d12_5 96 98 :=
  verify (jtrace% 12 4 96 98) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
