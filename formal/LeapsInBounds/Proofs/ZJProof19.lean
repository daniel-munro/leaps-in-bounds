import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u123 : Link (spec 12) d12_5 d12_6 237 243 :=
  verify (jtrace% 12 5 237 243) (by decide +kernel) (by decide +kernel)

theorem u124 : Link (spec 12) d12_5 d12_6 243 248 :=
  verify (jtrace% 12 5 243 248) (by decide +kernel) (by decide +kernel)

theorem u125 : Link (spec 12) d12_5 d12_6 248 254 :=
  verify (jtrace% 12 5 248 254) (by decide +kernel) (by decide +kernel)

theorem u126 : Link (spec 12) d12_5 d12_6 254 259 :=
  verify (jtrace% 12 5 254 259) (by decide +kernel) (by decide +kernel)

theorem u127 : Link (spec 12) d12_5 d12_6 259 264 :=
  verify (jtrace% 12 5 259 264) (by decide +kernel) (by decide +kernel)

theorem u128 : Link (spec 12) d12_5 d12_6 264 269 :=
  verify (jtrace% 12 5 264 269) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
