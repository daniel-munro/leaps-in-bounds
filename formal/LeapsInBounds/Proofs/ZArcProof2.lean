import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t10 : Link proto d2 d3 19 20 :=
  verify (rtrace% 2 19 20) (by decide +kernel) (by decide +kernel)

theorem t11 : Link proto d3 d4 0 8 :=
  verify (rtrace% 3 0 8) (by decide +kernel) (by decide +kernel)

theorem t12 : Link proto d3 d4 8 14 :=
  verify (rtrace% 3 8 14) (by decide +kernel) (by decide +kernel)

theorem t13 : Link proto d3 d4 14 20 :=
  verify (rtrace% 3 14 20) (by decide +kernel) (by decide +kernel)

theorem t14 : Link proto d3 d4 20 26 :=
  verify (rtrace% 3 20 26) (by decide +kernel) (by decide +kernel)

theorem t15 : Link proto d3 d4 26 31 :=
  verify (rtrace% 3 26 31) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
