import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t212 : Link proto d9 d10 206 242 :=
  verify (rtrace% 9 206 242) (by decide +kernel) (by decide +kernel)

theorem t213 : Link proto d9 d10 242 278 :=
  verify (rtrace% 9 242 278) (by decide +kernel) (by decide +kernel)

theorem t214 : Link proto d9 d10 278 314 :=
  verify (rtrace% 9 278 314) (by decide +kernel) (by decide +kernel)

theorem t215 : Link proto d9 d10 314 344 :=
  verify (rtrace% 9 314 344) (by decide +kernel) (by decide +kernel)

theorem t216 : Link proto d10 d11 0 22 :=
  verify (rtrace% 10 0 22) (by decide +kernel) (by decide +kernel)

theorem t217 : Link proto d10 d11 22 40 :=
  verify (rtrace% 10 22 40) (by decide +kernel) (by decide +kernel)

theorem t218 : Link proto d10 d11 40 49 :=
  verify (rtrace% 10 40 49) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
