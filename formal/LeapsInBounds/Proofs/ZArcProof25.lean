import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t130 : Link proto d6 d7 717 719 :=
  verify (rtrace% 6 717 719) (by decide +kernel) (by decide +kernel)

theorem t131 : Link proto d7 d8 0 36 :=
  verify (rtrace% 7 0 36) (by decide +kernel) (by decide +kernel)

theorem t132 : Link proto d7 d8 36 72 :=
  verify (rtrace% 7 36 72) (by decide +kernel) (by decide +kernel)

theorem t133 : Link proto d7 d8 72 103 :=
  verify (rtrace% 7 72 103) (by decide +kernel) (by decide +kernel)

theorem t134 : Link proto d7 d8 103 137 :=
  verify (rtrace% 7 103 137) (by decide +kernel) (by decide +kernel)

theorem t135 : Link proto d7 d8 137 169 :=
  verify (rtrace% 7 137 169) (by decide +kernel) (by decide +kernel)

theorem t136 : Link proto d7 d8 169 205 :=
  verify (rtrace% 7 169 205) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
