import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t21 : Link proto d3 d4 51 52 :=
  verify (rtrace% 3 51 52) (by decide +kernel) (by decide +kernel)

theorem t22 : Link proto d4 d5 0 13 :=
  verify (rtrace% 4 0 13) (by decide +kernel) (by decide +kernel)

theorem t23 : Link proto d4 d5 13 19 :=
  verify (rtrace% 4 13 19) (by decide +kernel) (by decide +kernel)

theorem t24 : Link proto d4 d5 19 29 :=
  verify (rtrace% 4 19 29) (by decide +kernel) (by decide +kernel)

theorem t25 : Link proto d4 d5 29 36 :=
  verify (rtrace% 4 29 36) (by decide +kernel) (by decide +kernel)

theorem t26 : Link proto d4 d5 36 41 :=
  verify (rtrace% 4 36 41) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
