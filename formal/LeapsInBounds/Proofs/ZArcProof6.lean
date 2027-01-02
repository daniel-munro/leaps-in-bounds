import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t32 : Link proto d4 d5 64 67 :=
  verify (rtrace% 4 64 67) (by decide +kernel) (by decide +kernel)

theorem t33 : Link proto d4 d5 67 75 :=
  verify (rtrace% 4 67 75) (by decide +kernel) (by decide +kernel)

theorem t34 : Link proto d4 d5 75 80 :=
  verify (rtrace% 4 75 80) (by decide +kernel) (by decide +kernel)

theorem t35 : Link proto d4 d5 80 84 :=
  verify (rtrace% 4 80 84) (by decide +kernel) (by decide +kernel)

theorem t36 : Link proto d4 d5 84 88 :=
  verify (rtrace% 4 84 88) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
