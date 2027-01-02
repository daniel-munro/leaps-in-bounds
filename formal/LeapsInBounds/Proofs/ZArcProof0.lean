import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t0 : Link proto d0 d1 0 1 :=
  verify (rtrace% 0 0 1) (by decide +kernel) (by decide +kernel)

theorem t1 : Link proto d1 d2 0 2 :=
  verify (rtrace% 1 0 2) (by decide +kernel) (by decide +kernel)

theorem t2 : Link proto d1 d2 2 4 :=
  verify (rtrace% 1 2 4) (by decide +kernel) (by decide +kernel)

theorem t3 : Link proto d2 d3 0 4 :=
  verify (rtrace% 2 0 4) (by decide +kernel) (by decide +kernel)

theorem t4 : Link proto d2 d3 4 8 :=
  verify (rtrace% 2 4 8) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
