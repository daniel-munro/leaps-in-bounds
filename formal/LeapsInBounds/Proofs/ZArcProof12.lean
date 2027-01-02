import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t63 : Link proto d5 d6 208 215 :=
  verify (rtrace% 5 208 215) (by decide +kernel) (by decide +kernel)

theorem t64 : Link proto d5 d6 215 221 :=
  verify (rtrace% 5 215 221) (by decide +kernel) (by decide +kernel)

theorem t65 : Link proto d5 d6 221 226 :=
  verify (rtrace% 5 221 226) (by decide +kernel) (by decide +kernel)

theorem t66 : Link proto d5 d6 226 233 :=
  verify (rtrace% 5 226 233) (by decide +kernel) (by decide +kernel)

theorem t67 : Link proto d5 d6 233 239 :=
  verify (rtrace% 5 233 239) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
