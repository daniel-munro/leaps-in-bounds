import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t178 : Link proto d8 d9 27 63 :=
  verify (rtrace% 8 27 63) (by decide +kernel) (by decide +kernel)

theorem t179 : Link proto d8 d9 63 99 :=
  verify (rtrace% 8 63 99) (by decide +kernel) (by decide +kernel)

theorem t180 : Link proto d8 d9 99 135 :=
  verify (rtrace% 8 99 135) (by decide +kernel) (by decide +kernel)

theorem t181 : Link proto d8 d9 135 171 :=
  verify (rtrace% 8 135 171) (by decide +kernel) (by decide +kernel)

theorem t182 : Link proto d8 d9 171 207 :=
  verify (rtrace% 8 171 207) (by decide +kernel) (by decide +kernel)

theorem t183 : Link proto d8 d9 207 243 :=
  verify (rtrace% 8 207 243) (by decide +kernel) (by decide +kernel)

theorem t184 : Link proto d8 d9 243 278 :=
  verify (rtrace% 8 243 278) (by decide +kernel) (by decide +kernel)

theorem t185 : Link proto d8 d9 278 314 :=
  verify (rtrace% 8 278 314) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
