import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t84 : Link proto d6 d7 160 196 :=
  verify (rtrace% 6 160 196) (by decide +kernel) (by decide +kernel)

theorem t85 : Link proto d6 d7 196 214 :=
  verify (rtrace% 6 196 214) (by decide +kernel) (by decide +kernel)

theorem t86 : Link proto d6 d7 214 229 :=
  verify (rtrace% 6 214 229) (by decide +kernel) (by decide +kernel)

theorem t87 : Link proto d6 d7 229 246 :=
  verify (rtrace% 6 229 246) (by decide +kernel) (by decide +kernel)

theorem t88 : Link proto d6 d7 246 263 :=
  verify (rtrace% 6 246 263) (by decide +kernel) (by decide +kernel)

theorem t89 : Link proto d6 d7 263 278 :=
  verify (rtrace% 6 263 278) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
