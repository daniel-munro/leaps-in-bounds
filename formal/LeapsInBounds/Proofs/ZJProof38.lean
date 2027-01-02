import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u235 : Link (spec 12) d12_9 d12_10 0 62 :=
  verify (jtrace% 12 9 0 62) (by decide +kernel) (by decide +kernel)

theorem u236 : Link (spec 12) d12_9 d12_10 62 123 :=
  verify (jtrace% 12 9 62 123) (by decide +kernel) (by decide +kernel)

theorem u237 : Link (spec 12) d12_9 d12_10 123 179 :=
  verify (jtrace% 12 9 123 179) (by decide +kernel) (by decide +kernel)

theorem u238 : Link (spec 12) d12_9 d12_10 179 238 :=
  verify (jtrace% 12 9 179 238) (by decide +kernel) (by decide +kernel)

theorem u239 : Link (spec 12) d12_9 d12_10 238 295 :=
  verify (jtrace% 12 9 238 295) (by decide +kernel) (by decide +kernel)

theorem u240 : Link (spec 12) d12_9 d12_10 295 344 :=
  verify (jtrace% 12 9 295 344) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
