import LeapsInBounds.Proofs.ZArcDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
set_option maxHeartbeats 900000000
set_option maxRecDepth 180000

theorem t58 : Link proto d5 d6 174 178 :=
  verify (rtrace% 5 174 178) (by decide +kernel) (by decide +kernel)

theorem t59 : Link proto d5 d6 178 182 :=
  verify (rtrace% 5 178 182) (by decide +kernel) (by decide +kernel)

theorem t60 : Link proto d5 d6 182 191 :=
  verify (rtrace% 5 182 191) (by decide +kernel) (by decide +kernel)

theorem t61 : Link proto d5 d6 191 201 :=
  verify (rtrace% 5 191 201) (by decide +kernel) (by decide +kernel)

theorem t62 : Link proto d5 d6 201 208 :=
  verify (rtrace% 5 201 208) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Record.Apex
