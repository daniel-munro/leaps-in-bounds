import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u107 : Link (spec 12) d12_5 d12_6 98 115 :=
  verify (jtrace% 12 5 98 115) (by decide +kernel) (by decide +kernel)

theorem u108 : Link (spec 12) d12_5 d12_6 115 124 :=
  verify (jtrace% 12 5 115 124) (by decide +kernel) (by decide +kernel)

theorem u109 : Link (spec 12) d12_5 d12_6 124 133 :=
  verify (jtrace% 12 5 124 133) (by decide +kernel) (by decide +kernel)

theorem u110 : Link (spec 12) d12_5 d12_6 133 142 :=
  verify (jtrace% 12 5 133 142) (by decide +kernel) (by decide +kernel)

theorem u111 : Link (spec 12) d12_5 d12_6 142 149 :=
  verify (jtrace% 12 5 142 149) (by decide +kernel) (by decide +kernel)

theorem u112 : Link (spec 12) d12_5 d12_6 149 156 :=
  verify (jtrace% 12 5 149 156) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
