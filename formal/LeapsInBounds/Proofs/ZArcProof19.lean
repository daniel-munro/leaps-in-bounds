import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t100 : Link proto d6 d7 441 454 :=
  verify (rtrace% 6 441 454) (by decide +kernel) (by decide +kernel)

theorem t101 : Link proto d6 d7 454 467 :=
  verify (rtrace% 6 454 467) (by decide +kernel) (by decide +kernel)

theorem t102 : Link proto d6 d7 467 477 :=
  verify (rtrace% 6 467 477) (by decide +kernel) (by decide +kernel)

theorem t103 : Link proto d6 d7 477 488 :=
  verify (rtrace% 6 477 488) (by decide +kernel) (by decide +kernel)

theorem t104 : Link proto d6 d7 488 500 :=
  verify (rtrace% 6 488 500) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
