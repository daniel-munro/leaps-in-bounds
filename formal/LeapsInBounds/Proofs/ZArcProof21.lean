import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t110 : Link proto d6 d7 552 568 :=
  verify (rtrace% 6 552 568) (by decide +kernel) (by decide +kernel)

theorem t111 : Link proto d6 d7 568 580 :=
  verify (rtrace% 6 568 580) (by decide +kernel) (by decide +kernel)

theorem t112 : Link proto d6 d7 580 590 :=
  verify (rtrace% 6 580 590) (by decide +kernel) (by decide +kernel)

theorem t113 : Link proto d6 d7 590 599 :=
  verify (rtrace% 6 590 599) (by decide +kernel) (by decide +kernel)

theorem t114 : Link proto d6 d7 599 608 :=
  verify (rtrace% 6 599 608) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
