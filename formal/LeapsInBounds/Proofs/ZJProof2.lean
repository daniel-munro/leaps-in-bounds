import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u25 : Link (spec 11) d11_5 d11_6 36 46 :=
  verify (jtrace% 11 5 36 46) (by decide +kernel) (by decide +kernel)

theorem u26 : Link (spec 11) d11_5 d11_6 46 52 :=
  verify (jtrace% 11 5 46 52) (by decide +kernel) (by decide +kernel)

theorem u27 : Link (spec 11) d11_6 d11_7 0 26 :=
  verify (jtrace% 11 6 0 26) (by decide +kernel) (by decide +kernel)

theorem u28 : Link (spec 11) d11_6 d11_7 26 58 :=
  verify (jtrace% 11 6 26 58) (by decide +kernel) (by decide +kernel)

theorem u29 : Link (spec 11) d11_6 d11_7 58 74 :=
  verify (jtrace% 11 6 58 74) (by decide +kernel) (by decide +kernel)

theorem u30 : Link (spec 11) d11_6 d11_7 74 90 :=
  verify (jtrace% 11 6 74 90) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
