import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u118 : Link (spec 12) d12_5 d12_6 197 207 :=
  verify (jtrace% 12 5 197 207) (by decide +kernel) (by decide +kernel)

theorem u119 : Link (spec 12) d12_5 d12_6 207 215 :=
  verify (jtrace% 12 5 207 215) (by decide +kernel) (by decide +kernel)

theorem u120 : Link (spec 12) d12_5 d12_6 215 222 :=
  verify (jtrace% 12 5 215 222) (by decide +kernel) (by decide +kernel)

theorem u121 : Link (spec 12) d12_5 d12_6 222 230 :=
  verify (jtrace% 12 5 222 230) (by decide +kernel) (by decide +kernel)

theorem u122 : Link (spec 12) d12_5 d12_6 230 237 :=
  verify (jtrace% 12 5 230 237) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
