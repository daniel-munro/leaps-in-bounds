import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t53 : Link proto d5 d6 141 147 :=
  verify (rtrace% 5 141 147) (by decide +kernel) (by decide +kernel)

theorem t54 : Link proto d5 d6 147 153 :=
  verify (rtrace% 5 147 153) (by decide +kernel) (by decide +kernel)

theorem t55 : Link proto d5 d6 153 158 :=
  verify (rtrace% 5 153 158) (by decide +kernel) (by decide +kernel)

theorem t56 : Link proto d5 d6 158 168 :=
  verify (rtrace% 5 158 168) (by decide +kernel) (by decide +kernel)

theorem t57 : Link proto d5 d6 168 174 :=
  verify (rtrace% 5 168 174) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
