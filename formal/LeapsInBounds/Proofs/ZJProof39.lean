import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u241 : Link (spec 12) d12_10 d12_11 0 51 :=
  verify (jtrace% 12 10 0 51) (by decide +kernel) (by decide +kernel)

theorem u242 : Link (spec 12) d12_11 d12_12 0 1 :=
  verify (jtrace% 12 11 0 1) (by decide +kernel) (by decide +kernel)

theorem u243 : Link (spec 12) d12_12 d12_13 0 5 :=
  verify (jtrace% 12 12 0 5) (by decide +kernel) (by decide +kernel)

theorem u244 : Link (spec 12) d12_13 d12_14 0 7 :=
  verify (jtrace% 12 13 0 7) (by decide +kernel) (by decide +kernel)

theorem u245 : Link (spec 12) d12_14 d12_15 0 6 :=
  verify (jtrace% 12 14 0 6) (by decide +kernel) (by decide +kernel)

theorem u246 : Link (spec 12) d12_15 blank 0 2 :=
  verify (jtrace% 12 15 0 2) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
