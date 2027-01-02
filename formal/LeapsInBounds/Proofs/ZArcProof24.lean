import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t125 : Link proto d6 d7 687 693 :=
  verify (rtrace% 6 687 693) (by decide +kernel) (by decide +kernel)

theorem t126 : Link proto d6 d7 693 701 :=
  verify (rtrace% 6 693 701) (by decide +kernel) (by decide +kernel)

theorem t127 : Link proto d6 d7 701 708 :=
  verify (rtrace% 6 701 708) (by decide +kernel) (by decide +kernel)

theorem t128 : Link proto d6 d7 708 712 :=
  verify (rtrace% 6 708 712) (by decide +kernel) (by decide +kernel)

theorem t129 : Link proto d6 d7 712 717 :=
  verify (rtrace% 6 712 717) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
