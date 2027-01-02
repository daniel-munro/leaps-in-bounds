import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t154 : Link proto d7 d8 651 670 :=
  verify (rtrace% 7 651 670) (by decide +kernel) (by decide +kernel)

theorem t155 : Link proto d7 d8 670 701 :=
  verify (rtrace% 7 670 701) (by decide +kernel) (by decide +kernel)

theorem t156 : Link proto d7 d8 701 723 :=
  verify (rtrace% 7 701 723) (by decide +kernel) (by decide +kernel)

theorem t157 : Link proto d7 d8 723 746 :=
  verify (rtrace% 7 723 746) (by decide +kernel) (by decide +kernel)

theorem t158 : Link proto d7 d8 746 765 :=
  verify (rtrace% 7 746 765) (by decide +kernel) (by decide +kernel)

theorem t159 : Link proto d7 d8 765 782 :=
  verify (rtrace% 7 765 782) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
