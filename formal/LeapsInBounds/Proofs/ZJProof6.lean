import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u49 : Link (spec 11) d11_8 d11_9 151 186 :=
  verify (jtrace% 11 8 151 186) (by decide +kernel) (by decide +kernel)

theorem u50 : Link (spec 11) d11_8 d11_9 186 242 :=
  verify (jtrace% 11 8 186 242) (by decide +kernel) (by decide +kernel)

theorem u51 : Link (spec 11) d11_8 d11_9 242 292 :=
  verify (jtrace% 11 8 242 292) (by decide +kernel) (by decide +kernel)

theorem u52 : Link (spec 11) d11_8 d11_9 292 333 :=
  verify (jtrace% 11 8 292 333) (by decide +kernel) (by decide +kernel)

theorem u53 : Link (spec 11) d11_8 d11_9 333 365 :=
  verify (jtrace% 11 8 333 365) (by decide +kernel) (by decide +kernel)

theorem u54 : Link (spec 11) d11_8 d11_9 365 399 :=
  verify (jtrace% 11 8 365 399) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
