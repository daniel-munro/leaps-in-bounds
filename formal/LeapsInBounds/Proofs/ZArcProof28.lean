import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t149 : Link proto d7 d8 536 552 :=
  verify (rtrace% 7 536 552) (by decide +kernel) (by decide +kernel)

theorem t150 : Link proto d7 d8 552 574 :=
  verify (rtrace% 7 552 574) (by decide +kernel) (by decide +kernel)

theorem t151 : Link proto d7 d8 574 596 :=
  verify (rtrace% 7 574 596) (by decide +kernel) (by decide +kernel)

theorem t152 : Link proto d7 d8 596 621 :=
  verify (rtrace% 7 596 621) (by decide +kernel) (by decide +kernel)

theorem t153 : Link proto d7 d8 621 651 :=
  verify (rtrace% 7 621 651) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
