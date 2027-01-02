import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t78 : Link proto d5 d6 280 282 :=
  verify (rtrace% 5 280 282) (by decide +kernel) (by decide +kernel)

theorem t79 : Link proto d6 d7 0 36 :=
  verify (rtrace% 6 0 36) (by decide +kernel) (by decide +kernel)

theorem t80 : Link proto d6 d7 36 72 :=
  verify (rtrace% 6 36 72) (by decide +kernel) (by decide +kernel)

theorem t81 : Link proto d6 d7 72 108 :=
  verify (rtrace% 6 72 108) (by decide +kernel) (by decide +kernel)

theorem t82 : Link proto d6 d7 108 135 :=
  verify (rtrace% 6 108 135) (by decide +kernel) (by decide +kernel)

theorem t83 : Link proto d6 d7 135 160 :=
  verify (rtrace% 6 135 160) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
