import LeapsInBounds.Proofs.ZJDeck

namespace LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
set_option maxHeartbeats 950000000
set_option maxRecDepth 250000

theorem u113 : Link (spec 12) d12_5 d12_6 156 165 :=
  verify (jtrace% 12 5 156 165) (by decide +kernel) (by decide +kernel)

theorem u114 : Link (spec 12) d12_5 d12_6 165 173 :=
  verify (jtrace% 12 5 165 173) (by decide +kernel) (by decide +kernel)

theorem u115 : Link (spec 12) d12_5 d12_6 173 178 :=
  verify (jtrace% 12 5 173 178) (by decide +kernel) (by decide +kernel)

theorem u116 : Link (spec 12) d12_5 d12_6 178 183 :=
  verify (jtrace% 12 5 178 183) (by decide +kernel) (by decide +kernel)

theorem u117 : Link (spec 12) d12_5 d12_6 183 197 :=
  verify (jtrace% 12 5 183 197) (by decide +kernel) (by decide +kernel)

end LeapsInBounds.Proofs.EdgeNeighborhood.Span.Hint
