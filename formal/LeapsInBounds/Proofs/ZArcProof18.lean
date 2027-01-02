import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t95 : Link proto d6 d7 345 362 :=
  verify (rtrace% 6 345 362) (by decide +kernel) (by decide +kernel)

theorem t96 : Link proto d6 d7 362 382 :=
  verify (rtrace% 6 362 382) (by decide +kernel) (by decide +kernel)

theorem t97 : Link proto d6 d7 382 392 :=
  verify (rtrace% 6 382 392) (by decide +kernel) (by decide +kernel)

theorem t98 : Link proto d6 d7 392 410 :=
  verify (rtrace% 6 392 410) (by decide +kernel) (by decide +kernel)

theorem t99 : Link proto d6 d7 410 441 :=
  verify (rtrace% 6 410 441) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
