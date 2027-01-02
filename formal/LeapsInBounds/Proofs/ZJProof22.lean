import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u141 : Link (spec 12) d12_6 d12_7 266 284 :=
  verify (jtrace% 12 6 266 284) (by decide +kernel) (by decide +kernel)

theorem u142 : Link (spec 12) d12_6 d12_7 284 298 :=
  verify (jtrace% 12 6 284 298) (by decide +kernel) (by decide +kernel)

theorem u143 : Link (spec 12) d12_6 d12_7 298 313 :=
  verify (jtrace% 12 6 298 313) (by decide +kernel) (by decide +kernel)

theorem u144 : Link (spec 12) d12_6 d12_7 313 328 :=
  verify (jtrace% 12 6 313 328) (by decide +kernel) (by decide +kernel)

theorem u145 : Link (spec 12) d12_6 d12_7 328 350 :=
  verify (jtrace% 12 6 328 350) (by decide +kernel) (by decide +kernel)

theorem u146 : Link (spec 12) d12_6 d12_7 350 368 :=
  verify (jtrace% 12 6 350 368) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
