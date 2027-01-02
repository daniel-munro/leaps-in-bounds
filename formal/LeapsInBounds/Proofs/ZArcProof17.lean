import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t90 : Link proto d6 d7 278 291 :=
  verify (rtrace% 6 278 291) (by decide +kernel) (by decide +kernel)

theorem t91 : Link proto d6 d7 291 302 :=
  verify (rtrace% 6 291 302) (by decide +kernel) (by decide +kernel)

theorem t92 : Link proto d6 d7 302 315 :=
  verify (rtrace% 6 302 315) (by decide +kernel) (by decide +kernel)

theorem t93 : Link proto d6 d7 315 328 :=
  verify (rtrace% 6 315 328) (by decide +kernel) (by decide +kernel)

theorem t94 : Link proto d6 d7 328 345 :=
  verify (rtrace% 6 328 345) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
