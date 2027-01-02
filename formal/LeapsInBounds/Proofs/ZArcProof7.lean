import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t37 : Link proto d4 d5 88 91 :=
  verify (rtrace% 4 88 91) (by decide +kernel) (by decide +kernel)

theorem t38 : Link proto d4 d5 91 94 :=
  verify (rtrace% 4 91 94) (by decide +kernel) (by decide +kernel)

theorem t39 : Link proto d4 d5 94 96 :=
  verify (rtrace% 4 94 96) (by decide +kernel) (by decide +kernel)

theorem t40 : Link proto d4 d5 96 98 :=
  verify (rtrace% 4 96 98) (by decide +kernel) (by decide +kernel)

theorem t41 : Link proto d5 d6 0 26 :=
  verify (rtrace% 5 0 26) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
