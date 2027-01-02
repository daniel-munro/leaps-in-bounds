import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u76 : Link (spec 12) d12_3 d12_4 0 9 :=
  verify (jtrace% 12 3 0 9) (by decide +kernel) (by decide +kernel)

theorem u77 : Link (spec 12) d12_3 d12_4 9 15 :=
  verify (jtrace% 12 3 9 15) (by decide +kernel) (by decide +kernel)

theorem u78 : Link (spec 12) d12_3 d12_4 15 23 :=
  verify (jtrace% 12 3 15 23) (by decide +kernel) (by decide +kernel)

theorem u79 : Link (spec 12) d12_3 d12_4 23 28 :=
  verify (jtrace% 12 3 23 28) (by decide +kernel) (by decide +kernel)

theorem u80 : Link (spec 12) d12_3 d12_4 28 35 :=
  verify (jtrace% 12 3 28 35) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
