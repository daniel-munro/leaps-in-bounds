import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t219 : Link proto d11 d12 0 16 :=
  verify (rtrace% 11 0 16) (by decide +kernel) (by decide +kernel)

theorem t220 : Link proto d11 d12 16 31 :=
  verify (rtrace% 11 16 31) (by decide +kernel) (by decide +kernel)

theorem t221 : Link proto d11 d12 31 46 :=
  verify (rtrace% 11 31 46) (by decide +kernel) (by decide +kernel)

theorem t222 : Link proto d11 d12 46 52 :=
  verify (rtrace% 11 46 52) (by decide +kernel) (by decide +kernel)

theorem t223 : Link proto d12 d13 0 15 :=
  verify (rtrace% 12 0 15) (by decide +kernel) (by decide +kernel)

theorem t224 : Link proto d12 d13 15 31 :=
  verify (rtrace% 12 15 31) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
