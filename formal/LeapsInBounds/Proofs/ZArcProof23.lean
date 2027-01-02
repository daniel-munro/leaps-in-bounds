import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t120 : Link proto d6 d7 653 661 :=
  verify (rtrace% 6 653 661) (by decide +kernel) (by decide +kernel)

theorem t121 : Link proto d6 d7 661 667 :=
  verify (rtrace% 6 661 667) (by decide +kernel) (by decide +kernel)

theorem t122 : Link proto d6 d7 667 673 :=
  verify (rtrace% 6 667 673) (by decide +kernel) (by decide +kernel)

theorem t123 : Link proto d6 d7 673 681 :=
  verify (rtrace% 6 673 681) (by decide +kernel) (by decide +kernel)

theorem t124 : Link proto d6 d7 681 687 :=
  verify (rtrace% 6 681 687) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
