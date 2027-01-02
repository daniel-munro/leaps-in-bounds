import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u19 : Link (spec 11) d11_3 d11_4 0 9 :=
  verify (jtrace% 11 3 0 9) (by decide +kernel) (by decide +kernel)

theorem u20 : Link (spec 11) d11_3 d11_4 9 16 :=
  verify (jtrace% 11 3 9 16) (by decide +kernel) (by decide +kernel)

theorem u21 : Link (spec 11) d11_4 d11_5 0 13 :=
  verify (jtrace% 11 4 0 13) (by decide +kernel) (by decide +kernel)

theorem u22 : Link (spec 11) d11_4 d11_5 13 18 :=
  verify (jtrace% 11 4 13 18) (by decide +kernel) (by decide +kernel)

theorem u23 : Link (spec 11) d11_5 d11_6 0 20 :=
  verify (jtrace% 11 5 0 20) (by decide +kernel) (by decide +kernel)

theorem u24 : Link (spec 11) d11_5 d11_6 20 36 :=
  verify (jtrace% 11 5 20 36) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
