import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t172 : Link proto d7 d8 950 965 :=
  verify (rtrace% 7 950 965) (by decide +kernel) (by decide +kernel)

theorem t173 : Link proto d7 d8 965 977 :=
  verify (rtrace% 7 965 977) (by decide +kernel) (by decide +kernel)

theorem t174 : Link proto d7 d8 977 988 :=
  verify (rtrace% 7 977 988) (by decide +kernel) (by decide +kernel)

theorem t175 : Link proto d7 d8 988 995 :=
  verify (rtrace% 7 988 995) (by decide +kernel) (by decide +kernel)

theorem t176 : Link proto d7 d8 995 996 :=
  verify (rtrace% 7 995 996) (by decide +kernel) (by decide +kernel)

theorem t177 : Link proto d8 d9 0 27 :=
  verify (rtrace% 8 0 27) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
