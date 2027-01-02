import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u174 : Link (spec 12) d12_6 d12_7 711 716 :=
  verify (jtrace% 12 6 711 716) (by decide +kernel) (by decide +kernel)

theorem u175 : Link (spec 12) d12_6 d12_7 716 721 :=
  verify (jtrace% 12 6 716 721) (by decide +kernel) (by decide +kernel)

theorem u176 : Link (spec 12) d12_7 d12_8 0 57 :=
  verify (jtrace% 12 7 0 57) (by decide +kernel) (by decide +kernel)

theorem u177 : Link (spec 12) d12_7 d12_8 57 97 :=
  verify (jtrace% 12 7 57 97) (by decide +kernel) (by decide +kernel)

theorem u178 : Link (spec 12) d12_7 d12_8 97 138 :=
  verify (jtrace% 12 7 97 138) (by decide +kernel) (by decide +kernel)

theorem u179 : Link (spec 12) d12_7 d12_8 138 178 :=
  verify (jtrace% 12 7 138 178) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
