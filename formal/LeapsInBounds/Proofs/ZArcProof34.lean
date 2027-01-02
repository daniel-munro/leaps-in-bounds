import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t186 : Link proto d8 d9 314 350 :=
  verify (rtrace% 8 314 350) (by decide +kernel) (by decide +kernel)

theorem t187 : Link proto d8 d9 350 386 :=
  verify (rtrace% 8 350 386) (by decide +kernel) (by decide +kernel)

theorem t188 : Link proto d8 d9 386 422 :=
  verify (rtrace% 8 386 422) (by decide +kernel) (by decide +kernel)

theorem t189 : Link proto d8 d9 422 458 :=
  verify (rtrace% 8 422 458) (by decide +kernel) (by decide +kernel)

theorem t190 : Link proto d8 d9 458 494 :=
  verify (rtrace% 8 458 494) (by decide +kernel) (by decide +kernel)

theorem t191 : Link proto d8 d9 494 530 :=
  verify (rtrace% 8 494 530) (by decide +kernel) (by decide +kernel)

theorem t192 : Link proto d8 d9 530 566 :=
  verify (rtrace% 8 530 566) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
