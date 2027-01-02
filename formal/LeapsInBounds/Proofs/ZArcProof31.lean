import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t166 : Link proto d7 d8 864 881 :=
  verify (rtrace% 7 864 881) (by decide +kernel) (by decide +kernel)

theorem t167 : Link proto d7 d8 881 892 :=
  verify (rtrace% 7 881 892) (by decide +kernel) (by decide +kernel)

theorem t168 : Link proto d7 d8 892 903 :=
  verify (rtrace% 7 892 903) (by decide +kernel) (by decide +kernel)

theorem t169 : Link proto d7 d8 903 919 :=
  verify (rtrace% 7 903 919) (by decide +kernel) (by decide +kernel)

theorem t170 : Link proto d7 d8 919 937 :=
  verify (rtrace% 7 919 937) (by decide +kernel) (by decide +kernel)

theorem t171 : Link proto d7 d8 937 950 :=
  verify (rtrace% 7 937 950) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
