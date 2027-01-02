import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u43 : Link (spec 11) d11_7 d11_8 216 236 :=
  verify (jtrace% 11 7 216 236) (by decide +kernel) (by decide +kernel)

theorem u44 : Link (spec 11) d11_7 d11_8 236 249 :=
  verify (jtrace% 11 7 236 249) (by decide +kernel) (by decide +kernel)

theorem u45 : Link (spec 11) d11_8 d11_9 0 36 :=
  verify (jtrace% 11 8 0 36) (by decide +kernel) (by decide +kernel)

theorem u46 : Link (spec 11) d11_8 d11_9 36 77 :=
  verify (jtrace% 11 8 36 77) (by decide +kernel) (by decide +kernel)

theorem u47 : Link (spec 11) d11_8 d11_9 77 113 :=
  verify (jtrace% 11 8 77 113) (by decide +kernel) (by decide +kernel)

theorem u48 : Link (spec 11) d11_8 d11_9 113 151 :=
  verify (jtrace% 11 8 113 151) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
