import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t115 : Link proto d6 d7 608 619 :=
  verify (rtrace% 6 608 619) (by decide +kernel) (by decide +kernel)

theorem t116 : Link proto d6 d7 619 629 :=
  verify (rtrace% 6 619 629) (by decide +kernel) (by decide +kernel)

theorem t117 : Link proto d6 d7 629 638 :=
  verify (rtrace% 6 629 638) (by decide +kernel) (by decide +kernel)

theorem t118 : Link proto d6 d7 638 645 :=
  verify (rtrace% 6 638 645) (by decide +kernel) (by decide +kernel)

theorem t119 : Link proto d6 d7 645 653 :=
  verify (rtrace% 6 645 653) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
