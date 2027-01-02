import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t27 : Link proto d4 d5 41 47 :=
  verify (rtrace% 4 41 47) (by decide +kernel) (by decide +kernel)

theorem t28 : Link proto d4 d5 47 52 :=
  verify (rtrace% 4 47 52) (by decide +kernel) (by decide +kernel)

theorem t29 : Link proto d4 d5 52 56 :=
  verify (rtrace% 4 52 56) (by decide +kernel) (by decide +kernel)

theorem t30 : Link proto d4 d5 56 60 :=
  verify (rtrace% 4 56 60) (by decide +kernel) (by decide +kernel)

theorem t31 : Link proto d4 d5 60 64 :=
  verify (rtrace% 4 60 64) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
