import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t137 : Link proto d7 d8 205 238 :=
  verify (rtrace% 7 205 238) (by decide +kernel) (by decide +kernel)

theorem t138 : Link proto d7 d8 238 264 :=
  verify (rtrace% 7 238 264) (by decide +kernel) (by decide +kernel)

theorem t139 : Link proto d7 d8 264 299 :=
  verify (rtrace% 7 264 299) (by decide +kernel) (by decide +kernel)

theorem t140 : Link proto d7 d8 299 335 :=
  verify (rtrace% 7 299 335) (by decide +kernel) (by decide +kernel)

theorem t141 : Link proto d7 d8 335 357 :=
  verify (rtrace% 7 335 357) (by decide +kernel) (by decide +kernel)

theorem t142 : Link proto d7 d8 357 389 :=
  verify (rtrace% 7 357 389) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
