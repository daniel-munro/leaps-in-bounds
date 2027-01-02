import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u135 : Link (spec 12) d12_6 d12_7 96 136 :=
  verify (jtrace% 12 6 96 136) (by decide +kernel) (by decide +kernel)

theorem u136 : Link (spec 12) d12_6 d12_7 136 167 :=
  verify (jtrace% 12 6 136 167) (by decide +kernel) (by decide +kernel)

theorem u137 : Link (spec 12) d12_6 d12_7 167 207 :=
  verify (jtrace% 12 6 167 207) (by decide +kernel) (by decide +kernel)

theorem u138 : Link (spec 12) d12_6 d12_7 207 225 :=
  verify (jtrace% 12 6 207 225) (by decide +kernel) (by decide +kernel)

theorem u139 : Link (spec 12) d12_6 d12_7 225 246 :=
  verify (jtrace% 12 6 225 246) (by decide +kernel) (by decide +kernel)

theorem u140 : Link (spec 12) d12_6 d12_7 246 266 :=
  verify (jtrace% 12 6 246 266) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
