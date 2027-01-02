import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t143 : Link proto d7 d8 389 419 :=
  verify (rtrace% 7 389 419) (by decide +kernel) (by decide +kernel)

theorem t144 : Link proto d7 d8 419 445 :=
  verify (rtrace% 7 419 445) (by decide +kernel) (by decide +kernel)

theorem t145 : Link proto d7 d8 445 461 :=
  verify (rtrace% 7 445 461) (by decide +kernel) (by decide +kernel)

theorem t146 : Link proto d7 d8 461 484 :=
  verify (rtrace% 7 461 484) (by decide +kernel) (by decide +kernel)

theorem t147 : Link proto d7 d8 484 507 :=
  verify (rtrace% 7 484 507) (by decide +kernel) (by decide +kernel)

theorem t148 : Link proto d7 d8 507 536 :=
  verify (rtrace% 7 507 536) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
