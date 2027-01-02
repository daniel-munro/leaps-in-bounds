import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u147 : Link (spec 12) d12_6 d12_7 368 389 :=
  verify (jtrace% 12 6 368 389) (by decide +kernel) (by decide +kernel)

theorem u148 : Link (spec 12) d12_6 d12_7 389 399 :=
  verify (jtrace% 12 6 389 399) (by decide +kernel) (by decide +kernel)

theorem u149 : Link (spec 12) d12_6 d12_7 399 441 :=
  verify (jtrace% 12 6 399 441) (by decide +kernel) (by decide +kernel)

theorem u150 : Link (spec 12) d12_6 d12_7 441 457 :=
  verify (jtrace% 12 6 441 457) (by decide +kernel) (by decide +kernel)

theorem u151 : Link (spec 12) d12_6 d12_7 457 472 :=
  verify (jtrace% 12 6 457 472) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
