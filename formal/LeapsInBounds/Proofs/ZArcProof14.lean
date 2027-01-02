import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t73 : Link proto d5 d6 261 266 :=
  verify (rtrace% 5 261 266) (by decide +kernel) (by decide +kernel)

theorem t74 : Link proto d5 d6 266 270 :=
  verify (rtrace% 5 266 270) (by decide +kernel) (by decide +kernel)

theorem t75 : Link proto d5 d6 270 273 :=
  verify (rtrace% 5 270 273) (by decide +kernel) (by decide +kernel)

theorem t76 : Link proto d5 d6 273 276 :=
  verify (rtrace% 5 273 276) (by decide +kernel) (by decide +kernel)

theorem t77 : Link proto d5 d6 276 280 :=
  verify (rtrace% 5 276 280) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
