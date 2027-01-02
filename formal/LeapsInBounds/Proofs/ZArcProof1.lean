import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t5 : Link proto d2 d3 8 10 :=
  verify (rtrace% 2 8 10) (by decide +kernel) (by decide +kernel)

theorem t6 : Link proto d2 d3 10 13 :=
  verify (rtrace% 2 10 13) (by decide +kernel) (by decide +kernel)

theorem t7 : Link proto d2 d3 13 15 :=
  verify (rtrace% 2 13 15) (by decide +kernel) (by decide +kernel)

theorem t8 : Link proto d2 d3 15 17 :=
  verify (rtrace% 2 15 17) (by decide +kernel) (by decide +kernel)

theorem t9 : Link proto d2 d3 17 19 :=
  verify (rtrace% 2 17 19) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
