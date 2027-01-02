import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t199 : Link proto d8 d9 748 776 :=
  verify (rtrace% 8 748 776) (by decide +kernel) (by decide +kernel)

theorem t200 : Link proto d8 d9 776 806 :=
  verify (rtrace% 8 776 806) (by decide +kernel) (by decide +kernel)

theorem t201 : Link proto d8 d9 806 836 :=
  verify (rtrace% 8 806 836) (by decide +kernel) (by decide +kernel)

theorem t202 : Link proto d8 d9 836 872 :=
  verify (rtrace% 8 836 872) (by decide +kernel) (by decide +kernel)

theorem t203 : Link proto d8 d9 872 898 :=
  verify (rtrace% 8 872 898) (by decide +kernel) (by decide +kernel)

theorem t204 : Link proto d8 d9 898 931 :=
  verify (rtrace% 8 898 931) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
