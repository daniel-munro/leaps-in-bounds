import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t42 : Link proto d5 d6 26 38 :=
  verify (rtrace% 5 26 38) (by decide +kernel) (by decide +kernel)

theorem t43 : Link proto d5 d6 38 53 :=
  verify (rtrace% 5 38 53) (by decide +kernel) (by decide +kernel)

theorem t44 : Link proto d5 d6 53 68 :=
  verify (rtrace% 5 53 68) (by decide +kernel) (by decide +kernel)

theorem t45 : Link proto d5 d6 68 80 :=
  verify (rtrace% 5 68 80) (by decide +kernel) (by decide +kernel)

theorem t46 : Link proto d5 d6 80 89 :=
  verify (rtrace% 5 80 89) (by decide +kernel) (by decide +kernel)

theorem t47 : Link proto d5 d6 89 97 :=
  verify (rtrace% 5 89 97) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
