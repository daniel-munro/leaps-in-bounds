import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t48 : Link proto d5 d6 97 107 :=
  verify (rtrace% 5 97 107) (by decide +kernel) (by decide +kernel)

theorem t49 : Link proto d5 d6 107 119 :=
  verify (rtrace% 5 107 119) (by decide +kernel) (by decide +kernel)

theorem t50 : Link proto d5 d6 119 126 :=
  verify (rtrace% 5 119 126) (by decide +kernel) (by decide +kernel)

theorem t51 : Link proto d5 d6 126 133 :=
  verify (rtrace% 5 126 133) (by decide +kernel) (by decide +kernel)

theorem t52 : Link proto d5 d6 133 141 :=
  verify (rtrace% 5 133 141) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
