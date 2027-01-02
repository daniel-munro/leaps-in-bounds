import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t205 : Link proto d8 d9 931 953 :=
  verify (rtrace% 8 931 953) (by decide +kernel) (by decide +kernel)

theorem t206 : Link proto d9 d10 0 26 :=
  verify (rtrace% 9 0 26) (by decide +kernel) (by decide +kernel)

theorem t207 : Link proto d9 d10 26 62 :=
  verify (rtrace% 9 26 62) (by decide +kernel) (by decide +kernel)

theorem t208 : Link proto d9 d10 62 98 :=
  verify (rtrace% 9 62 98) (by decide +kernel) (by decide +kernel)

theorem t209 : Link proto d9 d10 98 134 :=
  verify (rtrace% 9 98 134) (by decide +kernel) (by decide +kernel)

theorem t210 : Link proto d9 d10 134 170 :=
  verify (rtrace% 9 134 170) (by decide +kernel) (by decide +kernel)

theorem t211 : Link proto d9 d10 170 206 :=
  verify (rtrace% 9 170 206) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
