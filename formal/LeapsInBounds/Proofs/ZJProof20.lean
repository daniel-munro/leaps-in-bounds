import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u129 : Link (spec 12) d12_5 d12_6 269 273 :=
  verify (jtrace% 12 5 269 273) (by decide +kernel) (by decide +kernel)

theorem u130 : Link (spec 12) d12_5 d12_6 273 277 :=
  verify (jtrace% 12 5 273 277) (by decide +kernel) (by decide +kernel)

theorem u131 : Link (spec 12) d12_5 d12_6 277 281 :=
  verify (jtrace% 12 5 277 281) (by decide +kernel) (by decide +kernel)

theorem u132 : Link (spec 12) d12_5 d12_6 281 282 :=
  verify (jtrace% 12 5 281 282) (by decide +kernel) (by decide +kernel)

theorem u133 : Link (spec 12) d12_6 d12_7 0 48 :=
  verify (jtrace% 12 6 0 48) (by decide +kernel) (by decide +kernel)

theorem u134 : Link (spec 12) d12_6 d12_7 48 96 :=
  verify (jtrace% 12 6 48 96) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
