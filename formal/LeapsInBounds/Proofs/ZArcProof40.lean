import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t225 : Link proto d12 d13 31 45 :=
  verify (rtrace% 12 31 45) (by decide +kernel) (by decide +kernel)

theorem t226 : Link proto d12 d13 45 59 :=
  verify (rtrace% 12 45 59) (by decide +kernel) (by decide +kernel)

theorem t227 : Link proto d12 d13 59 72 :=
  verify (rtrace% 12 59 72) (by decide +kernel) (by decide +kernel)

theorem t228 : Link proto d12 d13 72 82 :=
  verify (rtrace% 12 72 82) (by decide +kernel) (by decide +kernel)

theorem t229 : Link proto d13 d14 0 15 :=
  verify (rtrace% 13 0 15) (by decide +kernel) (by decide +kernel)

theorem t230 : Link proto d13 d14 15 30 :=
  verify (rtrace% 13 15 30) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
