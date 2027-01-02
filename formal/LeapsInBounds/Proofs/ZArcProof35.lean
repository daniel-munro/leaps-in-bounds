import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t193 : Link proto d8 d9 566 596 :=
  verify (rtrace% 8 566 596) (by decide +kernel) (by decide +kernel)

theorem t194 : Link proto d8 d9 596 628 :=
  verify (rtrace% 8 596 628) (by decide +kernel) (by decide +kernel)

theorem t195 : Link proto d8 d9 628 660 :=
  verify (rtrace% 8 628 660) (by decide +kernel) (by decide +kernel)

theorem t196 : Link proto d8 d9 660 687 :=
  verify (rtrace% 8 660 687) (by decide +kernel) (by decide +kernel)

theorem t197 : Link proto d8 d9 687 721 :=
  verify (rtrace% 8 687 721) (by decide +kernel) (by decide +kernel)

theorem t198 : Link proto d8 d9 721 748 :=
  verify (rtrace% 8 721 748) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
