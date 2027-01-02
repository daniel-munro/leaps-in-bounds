import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t160 : Link proto d7 d8 782 794 :=
  verify (rtrace% 7 782 794) (by decide +kernel) (by decide +kernel)

theorem t161 : Link proto d7 d8 794 812 :=
  verify (rtrace% 7 794 812) (by decide +kernel) (by decide +kernel)

theorem t162 : Link proto d7 d8 812 826 :=
  verify (rtrace% 7 812 826) (by decide +kernel) (by decide +kernel)

theorem t163 : Link proto d7 d8 826 838 :=
  verify (rtrace% 7 826 838) (by decide +kernel) (by decide +kernel)

theorem t164 : Link proto d7 d8 838 850 :=
  verify (rtrace% 7 838 850) (by decide +kernel) (by decide +kernel)

theorem t165 : Link proto d7 d8 850 864 :=
  verify (rtrace% 7 850 864) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
