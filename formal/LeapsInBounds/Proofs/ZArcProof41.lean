import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t231 : Link proto d13 d14 30 45 :=
  verify (rtrace% 13 30 45) (by decide +kernel) (by decide +kernel)

theorem t232 : Link proto d13 d14 45 61 :=
  verify (rtrace% 13 45 61) (by decide +kernel) (by decide +kernel)

theorem t233 : Link proto d13 d14 61 69 :=
  verify (rtrace% 13 61 69) (by decide +kernel) (by decide +kernel)

theorem t234 : Link proto d14 d15 0 15 :=
  verify (rtrace% 14 0 15) (by decide +kernel) (by decide +kernel)

theorem t235 : Link proto d14 d15 15 24 :=
  verify (rtrace% 14 15 24) (by decide +kernel) (by decide +kernel)

theorem t236 : Link proto d15 blank 0 2 :=
  verify (rtrace% 15 0 2) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
