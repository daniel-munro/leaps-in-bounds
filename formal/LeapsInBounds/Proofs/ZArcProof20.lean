import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t105 : Link proto d6 d7 500 510 :=
  verify (rtrace% 6 500 510) (by decide +kernel) (by decide +kernel)

theorem t106 : Link proto d6 d7 510 521 :=
  verify (rtrace% 6 510 521) (by decide +kernel) (by decide +kernel)

theorem t107 : Link proto d6 d7 521 532 :=
  verify (rtrace% 6 521 532) (by decide +kernel) (by decide +kernel)

theorem t108 : Link proto d6 d7 532 542 :=
  verify (rtrace% 6 532 542) (by decide +kernel) (by decide +kernel)

theorem t109 : Link proto d6 d7 542 552 :=
  verify (rtrace% 6 542 552) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
