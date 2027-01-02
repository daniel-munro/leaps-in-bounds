import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u180 : Link (spec 12) d12_7 d12_8 178 221 :=
  verify (jtrace% 12 7 178 221) (by decide +kernel) (by decide +kernel)

theorem u181 : Link (spec 12) d12_7 d12_8 221 253 :=
  verify (jtrace% 12 7 221 253) (by decide +kernel) (by decide +kernel)

theorem u182 : Link (spec 12) d12_7 d12_8 253 295 :=
  verify (jtrace% 12 7 253 295) (by decide +kernel) (by decide +kernel)

theorem u183 : Link (spec 12) d12_7 d12_8 295 336 :=
  verify (jtrace% 12 7 295 336) (by decide +kernel) (by decide +kernel)

theorem u184 : Link (spec 12) d12_7 d12_8 336 364 :=
  verify (jtrace% 12 7 336 364) (by decide +kernel) (by decide +kernel)

theorem u185 : Link (spec 12) d12_7 d12_8 364 402 :=
  verify (jtrace% 12 7 364 402) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
