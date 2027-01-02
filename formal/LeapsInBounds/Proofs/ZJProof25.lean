import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u157 : Link (spec 12) d12_6 d12_7 536 548 :=
  verify (jtrace% 12 6 536 548) (by decide +kernel) (by decide +kernel)

theorem u158 : Link (spec 12) d12_6 d12_7 548 565 :=
  verify (jtrace% 12 6 548 565) (by decide +kernel) (by decide +kernel)

theorem u159 : Link (spec 12) d12_6 d12_7 565 581 :=
  verify (jtrace% 12 6 565 581) (by decide +kernel) (by decide +kernel)

theorem u160 : Link (spec 12) d12_6 d12_7 581 593 :=
  verify (jtrace% 12 6 581 593) (by decide +kernel) (by decide +kernel)

theorem u161 : Link (spec 12) d12_6 d12_7 593 604 :=
  verify (jtrace% 12 6 593 604) (by decide +kernel) (by decide +kernel)

theorem u162 : Link (spec 12) d12_6 d12_7 604 615 :=
  verify (jtrace% 12 6 604 615) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
