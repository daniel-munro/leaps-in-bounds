import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t68 : Link proto d5 d6 239 244 :=
  verify (rtrace% 5 239 244) (by decide +kernel) (by decide +kernel)

theorem t69 : Link proto d5 d6 244 248 :=
  verify (rtrace% 5 244 248) (by decide +kernel) (by decide +kernel)

theorem t70 : Link proto d5 d6 248 253 :=
  verify (rtrace% 5 248 253) (by decide +kernel) (by decide +kernel)

theorem t71 : Link proto d5 d6 253 257 :=
  verify (rtrace% 5 253 257) (by decide +kernel) (by decide +kernel)

theorem t72 : Link proto d5 d6 257 261 :=
  verify (rtrace% 5 257 261) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
