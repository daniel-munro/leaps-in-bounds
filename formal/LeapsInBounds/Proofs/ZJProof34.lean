import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u210 : Link (spec 12) d12_7 d12_8 959 972 :=
  verify (jtrace% 12 7 959 972) (by decide +kernel) (by decide +kernel)

theorem u211 : Link (spec 12) d12_7 d12_8 972 986 :=
  verify (jtrace% 12 7 972 986) (by decide +kernel) (by decide +kernel)

theorem u212 : Link (spec 12) d12_7 d12_8 986 995 :=
  verify (jtrace% 12 7 986 995) (by decide +kernel) (by decide +kernel)

theorem u213 : Link (spec 12) d12_7 d12_8 995 996 :=
  verify (jtrace% 12 7 995 996) (by decide +kernel) (by decide +kernel)

theorem u214 : Link (spec 12) d12_8 d12_9 0 60 :=
  verify (jtrace% 12 8 0 60) (by decide +kernel) (by decide +kernel)

theorem u215 : Link (spec 12) d12_8 d12_9 60 125 :=
  verify (jtrace% 12 8 60 125) (by decide +kernel) (by decide +kernel)

theorem u216 : Link (spec 12) d12_8 d12_9 125 190 :=
  verify (jtrace% 12 8 125 190) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
