import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u217 : Link (spec 12) d12_8 d12_9 190 246 :=
  verify (jtrace% 12 8 190 246) (by decide +kernel) (by decide +kernel)

theorem u218 : Link (spec 12) d12_8 d12_9 246 289 :=
  verify (jtrace% 12 8 246 289) (by decide +kernel) (by decide +kernel)

theorem u219 : Link (spec 12) d12_8 d12_9 289 339 :=
  verify (jtrace% 12 8 289 339) (by decide +kernel) (by decide +kernel)

theorem u220 : Link (spec 12) d12_8 d12_9 339 387 :=
  verify (jtrace% 12 8 339 387) (by decide +kernel) (by decide +kernel)

theorem u221 : Link (spec 12) d12_8 d12_9 387 438 :=
  verify (jtrace% 12 8 387 438) (by decide +kernel) (by decide +kernel)

theorem u222 : Link (spec 12) d12_8 d12_9 438 493 :=
  verify (jtrace% 12 8 438 493) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
