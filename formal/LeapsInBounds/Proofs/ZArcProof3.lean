import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t16 : Link proto d3 d4 31 35 :=
  verify (rtrace% 3 31 35) (by decide +kernel) (by decide +kernel)

theorem t17 : Link proto d3 d4 35 39 :=
  verify (rtrace% 3 35 39) (by decide +kernel) (by decide +kernel)

theorem t18 : Link proto d3 d4 39 45 :=
  verify (rtrace% 3 39 45) (by decide +kernel) (by decide +kernel)

theorem t19 : Link proto d3 d4 45 48 :=
  verify (rtrace% 3 45 48) (by decide +kernel) (by decide +kernel)

theorem t20 : Link proto d3 d4 48 51 :=
  verify (rtrace% 3 48 51) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
